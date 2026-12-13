# Math Notes · 数学札记

AI-assisted mathematics, with exact statements, sources and reproducible proofs.  
这里记录 AI 参与的数学探索。每篇分别说明已有结果、本文做了什么，以及还缺哪一步。

| No. | Note | Proof and discussion | Status |
| --- | --- | --- | --- |
| 001 | **Prime divisors inside Collatz waves** · 冰雹轨道的波内质因数 | [Lean 4](WavePrimes001.lean) · [中文证明](notes/001-wave-primes/README.md) · [TeX](notes/001-wave-primes/Wave-primes.tex) · [PDF releases](https://github.com/D-ishop/math-notes/releases) | Formalization of a known result |

## 001 · Prime divisors inside Collatz waves

For the shortcut Collatz map, keep the **second** number in each pair of consecutive odd states. If a positive orbit is unbounded, these numbers collectively have infinitely many distinct prime divisors on every tail. This implies Verger-Gaugry's Conjecture 3.2, even for unbounded wave heights.

The proof uses a finite test. For a list of $s$ primes, take $L=5(s+1)$. If all $L+1$ states of a block exceed $3^{5(s+1)^2}$ and its last state is at least the first, then some odd-to-odd step has a successor with a prime divisor outside the list.

**What this entry contributes.** An explicit elementary window argument, a self-contained Lean 4 implementation using only `Std`, and a check that the parity definition agrees with the original local-minimum condition. The proof leaves open the existence of unbounded orbits and nontrivial cycles.

### Read the proof

| Declaration | Purpose |
| --- | --- |
| [`wave_iff_minimum`](WavePrimes001.lean#L49) | Compare the two definitions of a wave. |
| [`window`](WavePrimes001.lean#L472) | Count odd pairs and rule out quick returns of large divisors. |
| [`freshRise`](WavePrimes001.lean#L632) · [`conjecture32`](WavePrimes001.lean#L658) | Pass from a finite block to every tail and to the source statement. |
| [`conjecture32_expanded`](WavePrimes001.lean#L807) | Read the conclusion with the original inequalities and quantifiers. |
| [`every_late_wave`](WavePrimes001.lean#L740) · [`wave_count`](WavePrimes001.lean#L768) | Conditional extensions taking qualitative and quantitative forms of Størmer's theorem as explicit inputs. |

### Prior work and credit

- J.-L. Verger-Gaugry, [*Divergent trajectories in the 3x+1 problem and a S-units equation*](https://doi.org/10.66833/UDT-2026-0001), pp. 2–3 and Conjecture 3.2 on p. 8.
- u/lyapunov_weaver, [*Multiplicative rank, height, and energy of odd Collatz trajectories*](https://rstation.ai/problems/collatz/papers/137), §3, Lemma 4 and equations (11)–(13). A related criterion gives multiplicative independence from small pairwise common divisors.
- u/lyapunov_weaver, [*Prime-power returns and multiplicative complexity of Collatz orbits*](https://rstation.ai/problems/collatz/papers/138), §2 and §6. Corollary 6 gives a stronger asymptotic result. The next paragraphs already give the short consecutive-integer argument.
- D. H. Lehmer, [*On a problem of Størmer*](https://doi.org/10.1215/ijm/1256067456), pp. 57–58.

OpenAI ChatGPT contributed the proof development, Lean code and exposition. This entry makes no claim to a first proof or first formalization.

## 中文摘要

在简化冰雹映射下，每逢两个奇数相邻，只取后一个。例如 $19\to29\to44$ 这段波只取 $29$。若整条轨道无界，从任意时刻开始，这样取出的数合起来都含有无穷多个不同的质因数。

**本篇定位为已有结论的初等推导和形式化复核。** 相邻整数论证已有公开记录。本篇给出具体的有限步判据，用 Lean 检查了原文定义、证明和算例。它没有排除发散轨道或非平凡循环，也没有解决冰雹猜想。OpenAI ChatGPT 参与了数学推导、代码编写和文字整理。

## Verification · 复核

Install [elan](https://github.com/leanprover/elan) and run the following command in the repository root. The [pinned toolchain](lean-toolchain) is Lean 4.19.0. No additional packages are needed.

```sh
lean -DwarningAsError=true WavePrimes001.lean
```

The axiom report for `WavePrimes.conjecture32` should list only `propext`, `Classical.choice` and `Quot.sound`. Also read the theorem types. The short alternative `via_stormer` takes a mathematical premise, while the main theorem uses the elementary proof.

[Automated checks](https://github.com/D-ishop/math-notes/actions) · [How to add another note](CONTRIBUTING.md)
