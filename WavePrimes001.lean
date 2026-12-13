import Std

/-!
# Prime divisors inside Collatz waves · Math Notes 001
Lean 4.19.0 · Std only · Run lean -DwarningAsError=true WavePrimes001.lean
Main result: WavePrimes.conjecture32. See also conjecture32_expanded.
The Størmer reduction has a separate, explicit premise.
Problem: J.-L. Verger-Gaugry, doi:10.66833/UDT-2026-0001, Conj. 3.2.
Prior argument and return method: u/lyapunov_weaver, Cor. 6 and discussion,
https://rstation.ai/problems/collatz/papers/138 (13 November 2026).
See also u/lyapunov_weaver, Lemma 4 and equations (11)-(13),
https://rstation.ai/problems/collatz/papers/137 (13 November 2026).
The Lean proof uses prime-power labels instead of the rank criterion.
OpenAI ChatGPT contributed the exposition and Lean formalization.
No claim of a first proof, a new theorem or the first formalization.
-/

/-! ## WavePrimes/Basic.lean -/

/-! The shortcut Collatz map. Index zero is the initial state. -/

namespace WavePrimes

/-- On an odd input, take the forced first halving in the same step. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2

/-- A sequence following the shortcut map at every index. -/
def Follows (u : Nat → Nat) : Prop := ∀ i, u (i + 1) = T (u i)

/-- The states eventually exceed every fixed bound. -/
def Escapes (u : Nat → Nat) : Prop := ∀ b : Nat, ∃ i : Nat, ∀ j ≥ i, b < u j

/-- A state in the interior of an ascending run, immediately after an odd step. -/
def Rise (u : Nat → Nat) (i : Nat) : Prop := u i % 2 = 1 ∧ u (i + 1) % 2 = 1

end WavePrimes

/-! ## WavePrimes/Wave.lean -/

namespace WavePrimes

/-- A maximal run of at least two odd states, beginning at index `a`. -/
def Wave (u : Nat → Nat) (a k : Nat) : Prop :=
  (a = 0 ∨ u (a-1) % 2 = 0) ∧ 2 ≤ k ∧
  (∀ j, a ≤ j → j < a+k → u j % 2 = 1) ∧ u (a+k) % 2 = 0

/-- Translate the parity test to the inequalities in the paper. At index
zero the initial odd state is declared a minimum by convention. -/
theorem wave_iff_minimum {u : Nat → Nat} (hu : Follows u) (h0 : u 0 % 2 = 1)
    (a k : Nat) :
    Wave u a k ↔
      (a = 0 ∨ (u (a-1) > u a ∧ u a < u (a+1))) ∧ 2 ≤ k ∧
      (∀ j, a < j → j < a+k → u j % 2 = 1) ∧ u (a+k) % 2 = 0 := by
  have step := hu a
  unfold T at step
  have prev (hne : a ≠ 0) : u a = T (u (a-1)) := by
    have h := hu (a-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)] at h
  constructor
  · rintro ⟨hm, hk, ho, he⟩
    refine ⟨?_, hk, fun j hj => ho j (Nat.le_of_lt hj), he⟩
    by_cases ha : a = 0
    · exact .inl ha
    have hp := prev ha
    have hh := hm.resolve_left ha
    have hodd := ho a (Nat.le_refl a) (by omega)
    rw [T, if_pos hh] at hp
    right
    split at step <;> omega
  · rintro ⟨hm, hk, ho, he⟩
    have ho' : u a % 2 = 1 := by
      rcases hm with h | h
      · rwa [h]
      · split at step <;> omega
    refine ⟨?_, hk, ?_, he⟩
    · rcases hm with h | h
      · exact .inl h
      · by_cases ha : a = 0
        · exact .inl ha
        have hp := prev ha
        unfold T at hp
        right
        split at hp <;> omega
    · intro j lo hi
      rcases Nat.eq_or_lt_of_le lo with h | h
      · rwa [← h]
      · exact ho j h hi

private theorem cancel_three {k x : Nat} (h : 2^k ∣ 3*x) : 2^k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2] at h ⊢
    obtain ⟨d, hd⟩ := h
    rw [Nat.mul_assoc] at hd
    have hdiv : 2^k ∣ 3*(x/2) := ⟨d, by omega⟩
    have heven : 2*(x/2) = x := by omega
    exact heven ▸ Nat.mul_dvd_mul_left 2 (ih hdiv)

/-- Each odd step replaces `x+1` by `3*(x+1)/2`, consuming one factor of two. -/
private theorem odd_run_dvd {u : Nat → Nat} (hu : Follows u) (i k : Nat)
    (ho : ∀ j, i ≤ j → j < i+k → u j % 2 = 1) : 2^k ∣ u i + 1 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hnext := ih (i+1) (fun j lo hi => ho j (by omega) (by omega))
    have hodd := ho i (Nat.le_refl i) (by omega)
    have hstep := hu i
    simp [T, hodd] at hstep
    have hmul : 3*(u i + 1) = 2*(u (i+1) + 1) := by omega
    apply cancel_three
    rw [hmul, Nat.pow_succ, Nat.mul_comm (2^k) 2]
    exact Nat.mul_dvd_mul_left 2 hnext

private theorem left_boundary (u : Nat → Nat) (i : Nat) (h : u i % 2 = 1) :
    ∃ a, a ≤ i ∧ (a = 0 ∨ u (a-1) % 2 = 0) ∧
      ∀ j, a ≤ j → j ≤ i → u j % 2 = 1 := by
  induction i with
  | zero =>
    refine ⟨0, Nat.le_refl 0, .inl rfl, ?_⟩
    intro j _ hj
    rwa [show j = 0 by omega]
  | succ i ih =>
    rcases Nat.mod_two_eq_zero_or_one (u i) with he | ho
    · refine ⟨i+1, Nat.le_refl _, .inr he, ?_⟩
      intro j lo hi
      rwa [show j = i+1 by omega]
    · obtain ⟨a, ha, hp, odd⟩ := ih ho
      refine ⟨a, by omega, hp, ?_⟩
      intro j lo hi
      by_cases hj : j = i+1
      · rwa [hj]
      · exact odd j lo (by omega)

/-- The first even state at or after the given index. -/
theorem right_boundary {u : Nat → Nat} (hu : Follows u) (i : Nat) :
    ∃ b, i ≤ b ∧ u b % 2 = 0 ∧ ∀ j, i ≤ j → j < b → u j % 2 = 1 := by
  apply Classical.byContradiction
  intro h
  have hall (k : Nat) : ∀ j, i ≤ j → j < i+k → u j % 2 = 1 := by
    induction k with
    | zero => intro j lo hi; omega
    | succ k ih =>
      intro j lo hi
      by_cases hj : j = i+k
      · subst j
        rcases Nat.mod_two_eq_zero_or_one (u (i+k)) with he | ho
        · exact False.elim (h ⟨i+k, lo, he, ih⟩)
        · exact ho
      · exact ih j lo (by omega)
  have hle := Nat.le_of_dvd (Nat.succ_pos (u i)) (odd_run_dvd hu i _ (hall (u i+1)))
  exact Nat.not_le_of_gt Nat.lt_two_pow_self hle

/-- Every adjacent pair of odd states belongs to a finite wave. -/
theorem wave_of_rise {u : Nat → Nat} (hu : Follows u) {i : Nat} (hr : Rise u i) :
    ∃ a k, Wave u a k ∧ a < i+1 ∧ i+1 < a+k := by
  obtain ⟨a, ha, hp, hl⟩ := left_boundary u i hr.1
  obtain ⟨b, hb, he, hrgt⟩ := right_boundary hu (i+1)
  have hlt : i+1 < b := by
    have ho := hr.2
    by_cases h : b = i+1
    · rw [h] at he
      omega
    · omega
  refine ⟨a, b-a, ⟨hp, by omega, ?_, ?_⟩, by omega, by omega⟩
  · intro j lo hi
    by_cases hj : j ≤ i
    · exact hl j lo hj
    · exact hrgt j (by omega) (by omega)
  · rwa [Nat.add_sub_of_le (by omega : a ≤ b)]

end WavePrimes

/-! ## WavePrimes/Smooth.lean -/

/-! A large integer supported on a finite list of primes has a large prime power divisor. -/

namespace WavePrimes

/-- A prime is at least two and has no positive divisors other than one and itself. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem primeDivisor (n : Nat) (hn : 2 ≤ n) :
    ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, h⟩, Nat.dvd_refl n⟩
    obtain ⟨d, hd⟩ := Classical.not_forall.mp h
    have hdvd : d ∣ n := Classical.byContradiction fun hnd => hd fun hdn => False.elim (hnd hdn)
    have hd0 : d ≠ 0 := by
      intro hz
      subst d
      have := Nat.eq_zero_of_zero_dvd hdvd
      omega
    have hd1 : d ≠ 1 := fun he => hd fun _ => Or.inl he
    have hne : d ≠ n := fun he => hd fun _ => Or.inr he
    have hle := Nat.le_of_dvd (by omega : 0 < n) hdvd
    obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
    exact ⟨p, hp, Nat.dvd_trans hpd hdvd⟩

/-- Split off the full power of p from a positive integer. -/
private theorem stripPower (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) :
    ∃ a m : Nat, n = p ^ a * m ∧ ¬ p ∣ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      have hlt : m < p * m := by
        simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p from hp) hm
      obtain ⟨a, t, he, ht⟩ := ih m hlt hm
      refine ⟨a+1, t, ?_, ht⟩
      rw [he, Nat.pow_succ, Nat.mul_comm (p ^ a) p, Nat.mul_assoc]
    · exact ⟨0, n, by simp, hd⟩

/-- Above B raised to the length of a list containing all prime divisors,
some prime power dividing n reaches B. Repetitions and nonprimes are allowed. -/
theorem largeDivisor (s : List Nat) (B n : Nat) (hb : 1 ≤ B) (hn : B ^ s.length < n)
    (hs : ∀ p : Nat, IsPrime p → p ∣ n → p ∈ s) :
    ∃ p : Nat, p ∈ s ∧ ∃ a : Nat, B ≤ p ^ a ∧ p ^ a ∣ n := by
  induction s generalizing n with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at hn
    obtain ⟨p, hp, hd⟩ := primeDivisor n hn
    have := hs p hp hd
    simp at this
  | cons p s ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (B ^ s.length) B] at hn
    by_cases hp : IsPrime p
    · obtain ⟨a, m, he, hpm⟩ := stripPower p n hp.1 (by omega)
      by_cases hpow : B ≤ p ^ a
      · exact ⟨p, List.mem_cons.mpr (Or.inl rfl), a, hpow, m, he⟩
      have hmn : m ∣ n := he.symm ▸ Nat.dvd_mul_left m (p ^ a)
      have hm : B ^ s.length < m := by
        rw [he] at hn
        exact Nat.lt_of_mul_lt_mul_left
          (Nat.lt_of_lt_of_le hn (Nat.mul_le_mul_right m (show p ^ a ≤ B by omega)))
      have hms : ∀ q : Nat, IsPrime q → q ∣ m → q ∈ s := by
        intro q hq hqm
        rcases List.mem_cons.mp (hs q hq (Nat.dvd_trans hqm hmn)) with heq | hqs
        · exact False.elim (hpm (heq ▸ hqm))
        · exact hqs
      obtain ⟨q, hqs, b, hq, hqm⟩ := ih m hm hms
      exact ⟨q, List.mem_cons.mpr (Or.inr hqs), b, hq, Nat.dvd_trans hqm hmn⟩
    · have hlt := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left (B ^ s.length) hb) hn
      have hns : ∀ q : Nat, IsPrime q → q ∣ n → q ∈ s := by
        intro q hq hqn
        rcases List.mem_cons.mp (hs q hq hqn) with heq | hqs
        · exact False.elim (hp (heq ▸ hq))
        · exact hqs
      obtain ⟨q, hqs, b, hq, hqn⟩ := ih n hlt hns
      exact ⟨q, List.mem_cons.mpr (Or.inr hqs), b, hq, hqn⟩

end WavePrimes

/-! ## WavePrimes/Statement.lean -/

/-!
# The prime pool of a Collatz trajectory

The definition follows the displayed union in Verger-Gaugry (2026), p. 3.
The first even state at the end of a wave is included. The proof will use
only states strictly between the minimum and that even state.
-/

namespace WavePrimes

/-- The orbit starting at `n`, indexed from zero. -/
def orbit (n : Nat) : Nat → Nat
  | 0 => n
  | i + 1 => T (orbit n i)

theorem orbit_follows (n : Nat) : Follows (orbit n) := fun _ => rfl

/-- The divisibility condition for one wave, tested on a prime p. -/
def WaveFactor (u : Nat → Nat) (a k p : Nat) : Prop :=
  p = 3 ∨ p ∣ (u a + 1) ∨ ∃ j, a < j ∧ j ≤ a + k ∧ p ∣ u j

/-- Prime p belongs to the union of the prime sets generated by the waves. -/
def Generated (u : Nat → Nat) (p : Nat) : Prop :=
  IsPrime p ∧ ∃ a k, Wave u a k ∧ WaveFactor u a k p

/-- The paper's Conjecture 3.2. A list models a finite set of allowed primes.
The conclusion says that no such list covers the generated prime pool. -/
def Conjecture32 : Prop :=
  ∀ n : Nat, 3 ≤ n → n % 2 = 1 → Escapes (orbit n) →
    ∀ s : List Nat, ∃ p : Nat, Generated (orbit n) p ∧ p ∉ s

/-- An odd successor of an odd state is strictly inside a wave. -/
theorem generated_of_rise {u : Nat → Nat} (hu : Follows u) {i p : Nat}
    (hr : Rise u i) (hp : IsPrime p) (hd : p ∣ u (i + 1)) : Generated u p := by
  obtain ⟨a, k, w, h₁, h₂⟩ := wave_of_rise hu hr
  exact ⟨hp, a, k, w, .inr (.inr ⟨i + 1, h₁, Nat.le_of_lt h₂, hd⟩)⟩

end WavePrimes

/-! ## WavePrimes/Return.lean -/

namespace WavePrimes

private theorem doubleOdd {x : Nat} (ho : x % 2 = 1) :
    2 * T x = 3 * x + 1 := by
  simp only [T, ho, Nat.one_ne_zero, if_false]
  omega

private theorem doubleEven {x : Nat} (he : x % 2 = 0) :
    2 * T x = x := by
  simp only [T, he, if_true]
  omega

/-- After an odd first step the affine offset is positive.  The upper
bound keeps the unused power of two, needed for the next odd step. -/
private theorem offsetAfterOdd {u : Nat → Nat} (hu : Follows u)
    {i : Nat} (ho : u i % 2 = 1) (k : Nat) :
    ∃ a c : Nat, 2 ^ (k + 1) * u (i + (k + 1)) = a * u i + c ∧
      0 < c ∧ c + 2 ^ (k + 1) ≤ 3 ^ (k + 1) := by
  induction k with
  | zero =>
    refine ⟨3, 1, ?_, by decide, by decide⟩
    rw [Nat.zero_add, Nat.pow_one, hu i, doubleOdd ho]
  | succ k ih =>
    obtain ⟨a, c, heq, hc, hbound⟩ := ih
    by_cases he : u (i + (k + 1)) % 2 = 0
    · refine ⟨a, c, ?_, hc, ?_⟩
      · rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.add_assoc, hu, doubleEven he]
        exact heq
      · rw [Nat.pow_succ 2 (k + 1), Nat.pow_succ 3 (k + 1)]
        omega
    · have hodd : u (i + (k + 1)) % 2 = 1 := by omega
      refine ⟨3 * a, 3 * c + 2 ^ (k + 1), ?_,
        Nat.add_pos_left (Nat.mul_pos (by decide) hc) _, ?_⟩
      · rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.add_assoc, hu, doubleOdd hodd,
            Nat.mul_add, Nat.mul_one, Nat.mul_left_comm _ 3, heq,
            Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
      · rw [Nat.pow_succ 2 (k + 1), Nat.pow_succ 3 (k + 1)]
        omega

/-- A divisor at least 3^L of an odd term cannot divide any of the
following L terms of the shortcut Collatz trajectory. -/
theorem noReturn {u : Nat → Nat} (hu : Follows u) {i j L d : Nat}
    (hij : i < j) (hgap : j ≤ i + L) (ho : u i % 2 = 1)
    (hd : 3 ^ L ≤ d) (hi : d ∣ u i) (hj : d ∣ u j) : False := by
  obtain ⟨k, h⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j from hij)
  have hj' : j = i + (k + 1) := by omega
  have hk : k + 1 ≤ L := by omega
  obtain ⟨a, c, heq, hc, hbound⟩ := offsetAfterOdd hu ho k
  rw [hj'] at hj
  have hsum := Nat.dvd_trans hj (Nat.dvd_mul_left _ (2 ^ (k + 1)))
  rw [heq] at hsum
  have hdc := (Nat.dvd_add_iff_right (Nat.dvd_trans hi (Nat.dvd_mul_left _ a))).mpr hsum
  have hle := Nat.le_of_dvd hc hdc
  have hpow := Nat.pow_le_pow_right (show 3 > 0 by decide) hk
  have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
  omega

end WavePrimes

/-! ## WavePrimes/Descent.lean -/

/-! A finite descent criterion for the shortcut map, counting adjacent odd pairs. -/

namespace WavePrimes

private def oddSteps (u : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => oddSteps u i n + u (i + n) % 2

/-- Summing the two endpoint parities over all adjacent pairs counts each
interior odd term twice. Only odd-odd pairs contribute more than one. -/
private theorem count_bound (u : Nat → Nat) (i n : Nat) :
    2 * oddSteps u i n + u (i+n) % 2 ≤ n +
      ((List.range n).filter (fun j => decide
        (u (i+j) % 2 = 1 ∧ u (i+j+1) % 2 = 1))).length + u i % 2 := by
  induction n with
  | zero => simp [oddSteps]
  | succ n ih =>
    rw [oddSteps, List.range_succ, List.filter_append, List.length_append,
      List.filter_cons]
    split <;> simp only [List.filter_nil, List.length_cons, List.length_nil,
      Nat.add_succ, Nat.add_zero] at * <;> simp only [decide_eq_true_eq] at * <;> omega

/-- The shift by one makes the odd step multiplicative. The cost of the
even steps is absorbed by the last term on the right. -/
private theorem growth_bound {u : Nat → Nat} (hu : Follows u) (i n : Nat) :
    2^n * (u (i+n) + 1) ≤ 3^(oddSteps u i n) * u i + 3^n := by
  induction n with
  | zero => simp [oddSteps]
  | succ n ih =>
    rw [oddSteps, Nat.add_succ i n, hu (i+n), Nat.pow_succ 2, Nat.mul_assoc]
    by_cases h : u (i+n) % 2 = 0
    · have he : 2 * (T (u (i+n)) + 1) = (u (i+n) + 1) + 1 := by
        rw [T, if_pos h]
        omega
      rw [he, h, Nat.add_zero (oddSteps u i n), Nat.pow_succ 3 n]
      rw [Nat.mul_add (2^n) (u (i+n)+1) 1, Nat.mul_one]
      have hpow := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) n
      omega
    · have ho : 2 * (T (u (i+n)) + 1) = 3 * (u (i+n) + 1) := by
        rw [T, if_neg h]
        omega
      have hodd : u (i+n) % 2 = 1 := by omega
      rw [ho, hodd, Nat.mul_left_comm, Nat.pow_succ 3, Nat.pow_succ 3 n,
        Nat.mul_comm (3 ^ oddSteps u i n) 3, Nat.mul_assoc]
      omega

/-- If a sufficiently large initial state has at most s adjacent odd pairs
in the next 5(s+1) steps, the final state is strictly smaller. -/
theorem drop_of_few_rises {u : Nat → Nat} (hu : Follows u) (i s : Nat)
    (hbig : 3 ^ (5*(s+1)) < u i)
    (hfew : ((List.range (5*(s+1))).filter (fun j =>
      decide (u (i+j) % 2 = 1 ∧ u (i+j+1) % 2 = 1))).length ≤ s) :
    u (i + 5*(s+1)) < u i := by
  have hcount := count_bound u i (5*(s+1))
  have hsteps : oddSteps u i (5*(s+1)) ≤ 3*(s+1) := by omega
  have hgap : 3 ^ (3*(s+1)) < 2 ^ (5*(s+1)) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (Nat.succ_ne_zero s)
  have hcoeff := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hsteps) hgap
  have hmul := Nat.mul_le_mul_right (u i) hcoeff
  rw [Nat.succ_mul] at hmul
  have hbound := growth_bound hu i (5*(s+1))
  rw [Nat.mul_add, Nat.mul_one] at hbound
  have hpos := Nat.zero_le (2 ^ (5*(s+1)))
  apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ (5*(s+1)))
  omega

end WavePrimes

/-! ## WavePrimes/Window.lean -/

/-!
# A finite window with many prime divisors

Use the prime-power return idea from u/lyapunov_weaver, §2 and Corollary 6,
in a single window of the shortcut map. No asymptotic estimates are needed.
-/

namespace WavePrimes

/-- A list of distinct positions cannot outnumber the possible labels when
every position has a label and no label can serve two positions. -/
private theorem count_labels (xs s : List Nat) (R : Nat → Nat → Prop)
    (nd : xs.Nodup)
    (assign : ∀ j ∈ xs, ∃ p ∈ s, R j p)
    (unique : ∀ j ∈ xs, ∀ k ∈ xs, ∀ p, R j p → R k p → j = k) :
    xs.length ≤ s.length := by
  induction xs generalizing s with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp nd
    obtain ⟨p, hp, hr⟩ := assign j (by simp)
    have hassign : ∀ k ∈ xs, ∃ q ∈ s.erase p, R k q := by
      intro k hk
      have hm : k ∈ j :: xs := List.mem_cons_of_mem j hk
      obtain ⟨q, hq, hkr⟩ := assign k hm
      have hne : q ≠ p := by
        intro heq
        subst q
        have hkj := unique k hm j (by simp) p hkr hr
        exact hj (hkj ▸ hk)
      exact ⟨q, (List.mem_erase_of_ne hne).mpr hq, hkr⟩
    have hcount := ih (s.erase p) hn hassign (fun k hk l hl =>
      unique k (List.mem_cons_of_mem _ hk) l (List.mem_cons_of_mem _ hl))
    rw [List.length_erase_of_mem hp] at hcount
    have := List.length_pos_of_mem hp
    rw [List.length_cons]
    omega

/-- The window has L transitions. Both endpoints are included when
checking the height condition. Only odd-to-odd transitions are sampled. -/
theorem window {u : Nat → Nat} (hu : Follows u) (s : List Nat) (i : Nat)
    (L : Nat) (hL : L = 5 * (s.length + 1))
    (high : ∀ j, i ≤ j → j ≤ i + L → (3 ^ L) ^ (s.length + 1) < u j)
    (nondecreasing_end : u i ≤ u (i + L)) :
    ∃ j, i ≤ j ∧ j < i + L ∧ Rise u j ∧
      ∃ p, IsPrime p ∧ p ∣ u (j+1) ∧ p ∉ s := by
  apply Classical.byContradiction
  intro none
  let xs := (List.range L).filter (fun j => decide
    (u (i+j) % 2 = 1 ∧ u (i+j+1) % 2 = 1))
  have mem {j : Nat} (h : j ∈ xs) : j < L ∧ Rise u (i+j) := by
    obtain ⟨hj, ho⟩ := List.mem_filter.mp h
    refine ⟨List.mem_range.mp hj, ?_⟩
    unfold Rise
    exact of_decide_eq_true ho
  have hb : 1 ≤ 3 ^ L := Nat.pow_pos (by decide)
  let R := fun j p : Nat => ∃ a : Nat, 3 ^ L ≤ p ^ a ∧ p ^ a ∣ u (i+j+1)
  have assign : ∀ j ∈ xs, ∃ p ∈ s, R j p := by
    intro j hj
    obtain ⟨hlt, hr⟩ := mem hj
    have hb' := Nat.pow_le_pow_right hb (Nat.le_succ s.length)
    apply largeDivisor s (3^L) _ hb
      (Nat.lt_of_le_of_lt hb' (high (i+j+1) (by omega) (by omega)))
    intro p hp hd
    exact Classical.byContradiction fun hn =>
      none ⟨i+j, by omega, by omega, hr, p, hp, hd, hn⟩
  have conflict : ∀ j ∈ xs, ∀ k ∈ xs, ∀ p, R j p → R k p → j < k → False := by
    intro j hj k hk p h1 h2 hjk
    obtain ⟨a, ha, hpa⟩ := h1
    obtain ⟨b, hbp, hpb⟩ := h2
    have hkl := (mem hk).1
    have ho := (mem hj).2.2
    rcases Nat.le_total a b with hab | hba
    · exact noReturn hu (i := i+j+1) (j := i+k+1) (by omega) (by omega)
        ho ha hpa (Nat.dvd_trans (Nat.pow_dvd_pow p hab) hpb)
    · exact noReturn hu (i := i+j+1) (j := i+k+1) (by omega) (by omega)
        ho hbp (Nat.dvd_trans (Nat.pow_dvd_pow p hba) hpa) hpb
  have bound : xs.length ≤ s.length := by
    apply count_labels xs s R (List.Nodup.sublist List.filter_sublist List.nodup_range) assign
    intro j hj k hk p h1 h2
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact conflict j hj k hk p h1 h2 h
    · exact conflict k hk j hj p h2 h1 h
  have h1 : 3 ^ L ≤ (3 ^ L) ^ (s.length + 1) := by
    simpa using Nat.pow_le_pow_right hb (show 1 ≤ s.length + 1 by omega)
  have h0 := Nat.lt_of_le_of_lt h1 (high i (Nat.le_refl _) (by omega))
  subst L
  exact Nat.not_lt_of_ge nondecreasing_end (drop_of_few_rises hu i s.length h0 bound)

end WavePrimes

/-! ## WavePrimes/Tail.lean -/

namespace WavePrimes

/-- On every tail there is a block of the prescribed length whose endpoint
is at least its start, by well-foundedness of the natural numbers. -/
theorem exists_not_drop (u : Nat → Nat) (i L : Nat) :
    ∃ k, i ≤ k ∧ u k ≤ u (k+L) := by
  apply Classical.byContradiction
  intro none
  have aux : ∀ t : Nat, ∃ k, i ≤ k ∧ u k + t ≤ u i := by
    intro t
    induction t with
    | zero => exact ⟨i, Nat.le_refl i, Nat.le_refl _⟩
    | succ t ih =>
      obtain ⟨k, hk, hv⟩ := ih
      have hlt : u (k+L) < u k := Nat.lt_of_not_ge (fun hle => none ⟨k, hk, hle⟩)
      exact ⟨k+L, by omega, by omega⟩
  obtain ⟨k, _, hk⟩ := aux (u i+1)
  omega

end WavePrimes

/-! ## WavePrimes/Escape.lean -/

namespace WavePrimes

/-- The sequence attains values above every fixed bound. -/
def Unbounded (u : Nat → Nat) : Prop := ∀ b : Nat, ∃ i : Nat, b < u i

private theorem prefix_bound (u : Nat → Nat) (k : Nat) :
    ∃ b, ∀ n ≤ k, u n ≤ b := by
  induction k with
  | zero =>
    refine ⟨u 0, ?_⟩
    intro n hn
    rw [show n = 0 by omega]
    exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (u (k+1)), ?_⟩
    intro n hn
    by_cases h : n ≤ k
    · exact Nat.le_trans (hb n h) (Nat.le_max_left _ _)
    · rw [show n = k+1 by omega]
      exact Nat.le_max_right _ _

/-- A repeated state would confine the whole trajectory to a finite prefix. -/
theorem no_repeat {u : Nat → Nat} (hu : Follows u) (h : Unbounded u)
    {i j : Nat} (hij : i < j) : u i ≠ u j := by
  intro heq
  have shift (k : Nat) : u (j+k) = u (i+k) := by
    induction k with
    | zero => exact heq.symm
    | succ k ih =>
      rw [Nat.add_succ, Nat.add_succ, hu (j+k), hu (i+k), ih]
  obtain ⟨b, hb⟩ := prefix_bound u j
  have bound (n : Nat) : u n ≤ b := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n ≤ j
      · exact hb n hn
      · have hs := shift (n-j)
        rw [Nat.add_sub_of_le (by omega : j ≤ n)] at hs
        rw [hs]
        exact ih (i+(n-j)) (by omega)
  obtain ⟨n, hn⟩ := h b
  exact Nat.not_le_of_gt hn (bound n)

/-- Every unbounded shortcut trajectory eventually leaves each finite interval. -/
theorem escapes_of_unbounded {u : Nat → Nat} (hu : Follows u) (h : Unbounded u) :
    Escapes u := by
  have lower (b : Nat) : ∃ i, ∀ j ≥ i, b ≤ u j := by
    induction b with
    | zero => exact ⟨0, fun j _ => Nat.zero_le (u j)⟩
    | succ b ih =>
      obtain ⟨i, hi⟩ := ih
      by_cases hit : ∃ k ≥ i, u k = b
      · obtain ⟨k, hk, heq⟩ := hit
        refine ⟨k+1, ?_⟩
        intro j hj
        have hle := hi j (by omega)
        have hne := no_repeat hu h (show k < j from hj)
        omega
      · refine ⟨i, ?_⟩
        intro j hj
        have hle := hi j hj
        have hne : u j ≠ b := fun heq => hit ⟨j, hj, heq⟩
        omega
  intro b
  exact lower (b+1)

end WavePrimes

/-! ## WavePrimes/Main.lean -/

/-!
# Prime divisors strictly inside waves

The proof uses only the local window lemma and elementary facts about tails.
There is no assumption about a uniform bound on wave heights.
-/

namespace WavePrimes

/-- On any tail of an escaping trajectory, some odd successor of an odd
state has a prime divisor outside any prescribed finite list. -/
theorem freshRise {u : Nat → Nat} (hu : Follows u) (he : Escapes u)
    (s : List Nat) (N : Nat) :
    ∃ j, N ≤ j ∧ Rise u j ∧ ∃ p, IsPrime p ∧ p ∣ u (j+1) ∧ p ∉ s := by
  let L := 5 * (s.length + 1)
  obtain ⟨i, hi⟩ := he ((3^L)^(s.length+1))
  obtain ⟨k, hk, hend⟩ := exists_not_drop u (i+N) L
  obtain ⟨j, hj, _, hr, hp⟩ :=
    window hu s k L rfl (fun t ht _ => hi t (by omega)) hend
  exact ⟨j, by omega, hr, hp⟩

/-- An equivalent useful bound formulation, starting from unboundedness. -/
theorem arbitrarily_large {u : Nat → Nat} (hu : Follows u) (h : Unbounded u)
    (b N : Nat) :
    ∃ j, N ≤ j ∧ Rise u j ∧ ∃ p, IsPrime p ∧ p ∣ u (j+1) ∧ b < p := by
  obtain ⟨j, hj, hr, p, hp, hd, hout⟩ :=
    freshRise hu (escapes_of_unbounded hu h) (List.range (b+1)) N
  rw [List.mem_range] at hout
  exact ⟨j, hj, hr, p, hp, hd, by omega⟩

/-- The prime pool of the waves cannot be covered by a finite list. -/
theorem generated_infinite {u : Nat → Nat} (hu : Follows u) (he : Escapes u)
    (s : List Nat) : ∃ p, Generated u p ∧ p ∉ s := by
  obtain ⟨j, _, hr, p, hp, hd, hout⟩ := freshRise hu he s 0
  exact ⟨p, generated_of_rise hu hr hp hd, hout⟩

/-- Verger-Gaugry, Conjecture 3.2 in Uniform Distribution Theory 21 (2026). -/
theorem conjecture32 : Conjecture32 := by
  intro n _ _ he s
  exact generated_infinite (orbit_follows n) he s

end WavePrimes

/-! ## WavePrimes/ShortProof.lean -/

/-!
# A separate reduction to Størmer's theorem

The classical input is an explicit argument, never a global axiom. This section
does not feed into the proof above. See u/lyapunov_weaver, §6, after Cor. 6.
-/

namespace WavePrimes

/-- Størmer's finiteness theorem, in a bound formulation for positive
consecutive integers whose prime factors lie in a fixed finite list. -/
def Stormer : Prop :=
  ∀ s : List Nat, ∃ b : Nat, ∀ v : Nat, b < v →
    ∃ p, IsPrime p ∧ (p ∣ v ∨ p ∣ (v+1)) ∧ p ∉ s

private theorem from_three {p x : Nat} (hp : IsPrime p) (hd : p ∣ 3*x) :
    p = 3 ∨ p ∣ x := by
  rcases hp.2 _ (Nat.gcd_dvd_left p 3) with h | h
  · have hh := Nat.gcd_mul_dvd_mul_gcd p 3 x
    rw [Nat.gcd_eq_left hd, h, Nat.one_mul] at hh
    exact .inr (Nat.dvd_trans hh (Nat.gcd_dvd_right _ _))
  · have ht := Nat.gcd_dvd_right p 3
    rw [h] at ht
    have hle := Nat.le_of_dvd (by decide : 0 < 3) ht
    have hne : p ≠ 2 := by
      intro heq
      subst p
      exact (by decide : ¬ 2 ∣ 3) ht
    have := hp.1
    exact .inl (by omega)

/-- From x > 2 a nondecreasing two-step block has two odd inputs. -/
private theorem two_steps {u : Nat → Nat} (hu : Follows u) {i : Nat}
    (hbig : 2 < u i) (hle : u i ≤ u (i+2)) : Rise u i := by
  have f := hu i
  have g := hu (i+1)
  change u i ≤ u (i+1+1) at hle
  unfold T at f g
  unfold Rise
  split at f <;> split at g <;> omega

/-- An escaping orbit has wave minima arbitrarily far out. -/
theorem late_wave {u : Nat → Nat} (hu : Follows u) (he : Escapes u) (N : Nat) :
    ∃ a k, N ≤ a ∧ Wave u a k := by
  obtain ⟨i, hi⟩ := he 2
  obtain ⟨b, hb, hbe, _⟩ := right_boundary hu (i+N)
  obtain ⟨j, hj, hle⟩ := exists_not_drop u b 2
  obtain ⟨a, k, w, haj, hjk⟩ := wave_of_rise hu (two_steps hu (hi j (by omega)) hle)
  refine ⟨a, k, ?_, w⟩
  apply Classical.byContradiction
  intro h
  have := w.2.2.1 b (by omega) (by omega)
  omega

/-- The wave accounts for every prime in the pair (v, v+1), v = T(μ). -/
theorem pair_factor {u : Nat → Nat} (hu : Follows u) {a k p : Nat}
    (w : Wave u a k) (hp : IsPrime p)
    (hd : p ∣ u (a+1) ∨ p ∣ (u (a+1)+1)) : WaveFactor u a k p := by
  have hk := w.2.1
  rcases hd with h | h
  · exact .inr (.inr ⟨a+1, by omega, by omega, h⟩)
  · have ho := w.2.2.1 a (Nat.le_refl a) (by omega)
    have f := hu a
    simp [T, ho] at f
    have heq : 3*(u a+1) = 2*(u (a+1)+1) := by omega
    have hd3 : p ∣ 3*(u a+1) := by
      rw [heq]
      exact Nat.dvd_trans h (Nat.dvd_mul_left _ 2)
    rcases from_three hp hd3 with h3 | hdmu
    · exact .inl h3
    · exact .inr (.inl hdmu)

/-- Conditional strengthening. Every sufficiently late wave contributes a
prime outside the chosen list. The cutoff depends on the list. -/
theorem every_late_wave (st : Stormer) {u : Nat → Nat} (hu : Follows u)
    (he : Escapes u) (s : List Nat) :
    ∃ i, ∀ a k, i ≤ a → Wave u a k →
      ∃ p, IsPrime p ∧ WaveFactor u a k p ∧ p ∉ s := by
  obtain ⟨b, hb⟩ := st s
  obtain ⟨i, hi⟩ := he b
  refine ⟨i, ?_⟩
  intro a k ha w
  obtain ⟨p, hp, hd, hout⟩ := hb (u (a+1)) (hi (a+1) (by omega))
  exact ⟨p, hp, pair_factor hu w hp hd, hout⟩

/-- The complete reduction to the qualitative form of Størmer's theorem. -/
theorem via_stormer (st : Stormer) : Conjecture32 := by
  intro n _ _ he s
  have hu := orbit_follows n
  obtain ⟨i, hi⟩ := every_late_wave st hu he s
  obtain ⟨a, k, ha, w⟩ := late_wave hu he i
  obtain ⟨p, hp, hf, hout⟩ := hi a k ha w
  exact ⟨p, ⟨hp, a, k, w, hf⟩, hout⟩

/-- The classical numerical bound for distinct positive consecutive pairs
supported on s primes. This separate input is recorded by Lehmer, p. 58. -/
def StormerCount : Prop :=
  ∀ s xs : List Nat, s.Nodup → (∀ p ∈ s, IsPrime p) → xs.Nodup →
    (∀ v ∈ xs, 0 < v ∧ ∀ p, IsPrime p → (p ∣ v ∨ p ∣ (v+1)) → p ∈ s) →
    xs.length ≤ 3^s.length - 2^s.length

/-- Conditional count for any finite selection of distinct wave indices. -/
theorem wave_count (st : StormerCount) {u : Nat → Nat} (hu : Follows u)
    (he : Unbounded u) (s starts : List Nat)
    (hs : s.Nodup) (hp : ∀ p ∈ s, IsPrime p) (hn : starts.Nodup)
    (hw : ∀ a ∈ starts, ∃ k, Wave u a k ∧
        ∀ p, IsPrime p → WaveFactor u a k p → p ∈ s) :
    starts.length ≤ 3^s.length - 2^s.length := by
  let f := fun a : Nat => u (a+1)
  have hnd : (starts.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hn
    intro a b hab
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact no_repeat hu he (show a+1 < b+1 by omega)
    · exact Ne.symm (no_repeat hu he (show b+1 < a+1 by omega))
  rw [← List.length_map (f := f)]
  apply st s _ hs hp hnd
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  obtain ⟨k, w, hcover⟩ := hw a ha
  refine ⟨?_, fun p hprime hd => hcover p hprime (pair_factor hu w hprime hd)⟩
  have hk := w.2.1
  have ho := w.2.2.1 (a+1) (by omega) (by omega)
  unfold f
  omega

end WavePrimes

/-! ## Audit.lean -/

/-!
# Public statement and examples

This file spells out the conclusion without the labels Conjecture32,
Generated, Wave, Follows, Escapes, Rise or IsPrime. The examples check
the indexing against Example 1.1 of the source paper.
-/

open WavePrimes

theorem WavePrimes.conjecture32_expanded (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1)
    (he : ∀ b : Nat, ∃ i : Nat, ∀ j ≥ i, b < orbit n j) (s : List Nat) :
    ∃ p : Nat, ((2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p) ∧
      (∃ a k : Nat,
        ((a = 0 ∨ (orbit n (a-1) > orbit n a ∧ orbit n a < orbit n (a+1))) ∧ 2 ≤ k ∧
         (∀ j, a < j → j < a+k → orbit n j % 2 = 1) ∧ orbit n (a+k) % 2 = 0) ∧
        (p = 3 ∨ p ∣ (orbit n a + 1) ∨ ∃ j, a < j ∧ j ≤ a+k ∧ p ∣ orbit n j))) ∧
      p ∉ s :=
  by
    obtain ⟨p, ⟨hp, a, k, w, hgen⟩, hout⟩ := conjecture32 n hn hodd he s
    exact ⟨p, ⟨hp, a, k, (wave_iff_minimum (orbit_follows n) hodd a k).mp w, hgen⟩, hout⟩

example : (List.range 7).map (orbit 19) = [19, 29, 44, 22, 11, 17, 26] := by decide

example : Wave (orbit 19) 0 2 := by
  refine ⟨.inl rfl, by decide, ?_, by decide⟩
  intro j _ hj
  have : j = 0 ∨ j = 1 := by omega
  rcases this with h | h <;> subst j <;> decide

example : Wave (orbit 19) 4 2 := by
  refine ⟨.inr (by decide), by decide, ?_, by decide⟩
  intro j hj hk
  have : j = 4 ∨ j = 5 := by omega
  rcases this with h | h <;> subst j <;> decide

example (k : Nat) : ¬ Wave (orbit 17) 0 k := by
  intro hw
  have hk := hw.2.1
  have odd := hw.2.2.1 1 (by decide) (by omega)
  exact (by decide : ¬ orbit 17 1 % 2 = 1) odd

/- Numerical example from section 3. All eleven states exceed the threshold,
and the odd successor at index 5 is divisible by 11, outside the list [5]. -/
example :
    ((List.range 11).map (orbit 3486784423)).all (fun x => decide (3^20 < x)) = true ∧
    orbit 3486784423 10 = 7446872594 ∧
    orbit 3486784423 1 = 5230176635 ∧ 5 ∣ orbit 3486784423 1 ∧
    orbit 3486784423 4 = 5883948715 ∧ orbit 3486784423 5 = 8825923073 ∧
    11 ∣ orbit 3486784423 5 := by decide

#check WavePrimes.conjecture32
#check WavePrimes.via_stormer
#print axioms WavePrimes.conjecture32
#print axioms WavePrimes.conjecture32_expanded
#print axioms WavePrimes.window
#print axioms WavePrimes.freshRise
#print axioms WavePrimes.arbitrarily_large
#print axioms WavePrimes.via_stormer
#print axioms WavePrimes.every_late_wave
#print axioms WavePrimes.wave_count
