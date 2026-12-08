-- Prove2me | Theorems.hex_22.hex_fb.Thm_TCS500_Atlas_TCS7179
-- name    : TCS500.Atlas.TCS7179
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:35.890469+00:00
-- url     : https://prove2.me/theorems/22fb33e0-34f1-5bdc-8c65-69ff8c51b8e1
-- title:
--   Truly subquadratic exact edit distance (TCS-7179)
-- statement:
--   For the binary alphabet $\Sigma=\{0,1\}$, do there exist constants $0<\varepsilon\le1$, $C>0$ and one uniform deterministic word-RAM algorithm $A$ such that for every $n\ge1$ and every $x,y\in\Sigma^n$, the algorithm outputs the exact unit-cost edit distance $\operatorname{ED}(x,y)$ in at most $C(n+1)^{2-\varepsilon}$ operations?
--
--   An edit inserts one symbol, deletes one symbol, or substitutes one symbol by the other; each operation costs 1. $ED(x,y)$ is the minimum total number of edits transforming the entire string x into the entire string y. Equal symbols can be retained at cost 0. The output is this integer, not necessarily a sequence of edits. Both strings have length n and are provided explicitly, one symbol per word. The word-RAM has $w=\operatorname{ceil}(4 \log _{2}(n+2))$ bits per word, zero-initialized addressable memory of w-bit words, and a fixed finite program independent of n. One operation reads or writes one addressed word, branches or compares words, or applies unsigned addition, subtraction or multiplication modulo $2^{w}$, integer division by a nonzero word with rounding down, a bitwise Boolean operation, or a logical shift by fewer than w positions. Constants are fixed by the program, and words cannot hold arbitrarily large integers in one step. The running time includes every memory access and arithmetic operation; no oracle, advice or input-dependent precomputed table is supplied. All preprocessing is charged. The time guarantee is worst-case over inputs, with no random coins or probability of error. The constant exponent saving $\varepsilon$ cannot tend to zero with n. The chosen binary alphabet is an explicit specialization of the imported phrase “a fixed finite alphabet”, supported by Bringmann–Künnemann’s binary-alphabet formulation; a unary alphabet would make the equal-length problem trivial.
--
--   A positive resolution supplies one algorithm with a proof of exact correctness for every binary input pair and a worst-case $O(n^{2- \varepsilon})$ bound for some fixed $\varepsilon >0$ in the specified model. A negative resolution rules out every such deterministic algorithm and every fixed positive exponent saving. A lower bound conditional on an unproved hypothesis is not an unconditional negative resolution. Faster approximation, special-case performance and logarithmic-factor savings do not meet the target.
-- source:
--   TCS-7179, Truly subquadratic exact edit distance, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7179. Arturs Backurs; Piotr Indyk Edit Distance Cannot Be Computed in Strongly Subquadratic Time (unless SETH is false), STOC 2015; full arXiv revision 4, 15 August 2017, introduction and §2: exact Levenshtein distance, SETH consequence and subsequent binary-alphabet refinement. https://arxiv.org/abs/1412.0348. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Word.lean (Atlas500.GroupC.WordRAM.TCS7179).

import Definitions.hex_f9.hex_6c.Def_TCS500_C_Word

theorem TCS500.Atlas.TCS7179 :
    Atlas500.GroupC.WordRAM.TCS7179 := by sorry
