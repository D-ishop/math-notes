# Adding a mathematical note · 后续条目怎么写

Use the next available three-digit number. Keep published identifiers stable even if a title is revised. Put the exposition and its editable source under `notes/NNN-short-title/`. Link the main statement and proof directly from the root index.

## A reader should be able to answer five questions

1. What is the exact statement, with its hypotheses and quantifiers?
2. What is already in the literature? Cite an equation, theorem or page and a stable link.
3. What work does this entry add? Separate a new formulation, an alternate proof, a formalization and a conjecture.
4. How can a reader check the result? Include the toolchain, command, expected dependencies and at least one useful test case.
5. What remains open? Include known limitations, unproved inputs and any human or AI contributions.

Use a descriptive Lean namespace for each note. A single `.lean` file is useful for small proofs. A larger entry may use a separate Lake project with its own toolchain and check command. Extend the automated checks when adding a formal result. Keep the proof of each main result independent of optional conjectural or external inputs.

## 中文速查

- 下一篇从编号 002 开始。按主题新建目录，在首页表格中加一行。
- 用一个可算的例子解释问题，再列出完整命题，尤其要写清“任意”“存在”和“充分大”的顺序。
- 标明文献中的位置，区分已知结论、证明改写、代码实现和待证猜想。记录人工与 AI 实际参与的环节。
- 形式化条目保留可执行的复核命令。既看公理清单，也读命题类型和定义。数值实验要记录范围和复现方法。
- 如果发现错误，在条目开头标注更正和影响范围。用新提交修正，保留原始讨论和历史。

## Reporting an issue

Please include the note number, the precise assertion or code line, and a minimal counterexample or verification log when possible. For a missing reference, a link and the relevant theorem number are particularly helpful.
