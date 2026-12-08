-- Prove2me | Theorems.hex_1c.hex_f3.Thm_TCS500_Atlas_TCS6598
-- name    : TCS500.Atlas.TCS6598
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:28.811347+00:00
-- url     : https://prove2.me/theorems/1cf3952d-701e-5926-b719-979a50c074fd
-- title:
--   Min-Plus Convolution Hypothesis (TCS-6598)
-- statement:
--   Does there exist a constant $\varepsilon\in(0,1)$ such that, for every fixed integer $a\ge1$, a uniform bounded-error randomized word-RAM algorithm computes the min-plus convolution of any two length-$n$ integer arrays with entries in $[-n^{a},n^{a}]$ in $O(n^{2-\varepsilon})$ worst-case time?
--
--   For $n\ge2$, input arrays $A=(a_{0},\ldots,a_{n-1})$ and $B=(b_{0},\ldots,b_{n-1})$ are explicitly listed. Output all $2n-1$ integers $c_{k}=\min\{a_{i}+b_{j}:0\le i,j<n,\ i+j=k\}$, for $0\le k\le2n-2$. Inputs need not be sorted or monotone. Use a uniform word RAM with word length $w=d\lceil\log_{2}(n+2)\rceil$, for a fixed positive integer $d$ chosen with the algorithm and large enough for its addresses and input values. Unit-cost instructions are word reads/writes, copying, comparisons, branching, Boolean operations, shifts, addition, subtraction and multiplication modulo $2^{w}$, and integer quotient and remainder with nonzero divisor. Shifts by at least $w$ return zero. Multiword computation is charged by its component instructions. The fixed finite program receives no advice or precomputed tables; all initialization, preprocessing and output writes count. Randomness consists of independent uniform random words, each generated at unit cost. On every input, the whole output must be correct with probability at least $2/3$. The time bound holds for every random execution, including unsuccessful ones. The exponent saving $\varepsilon$ is common to all fixed magnitude exponents $a$; the program, word-size constant and hidden time constant may depend on $a$. Signed entries and exact output sums use a constant number of words.
--
--   Use an array containing the length, then the entries of $A$, then those of $B$, in increasing index order. Inputs and outputs are signed two’s-complement words. Choose the fixed width factor large enough that all sums in $[-2n^a,2n^a]$ fit in one signed word and the input fits in the address space.
--
--   Give a complete Lean-checked proof that some fixed $\varepsilon\in(0,1)$ permits the stated family of uniform algorithms for every fixed magnitude exponent $a$, with worst-case time and whole-output success guarantees, or prove the logical negation in Lean. In the negation, every proposed saving $\varepsilon$ fails for at least one fixed $a$, allowing all permitted algorithms and their constants. Neither a conditional hardness implication nor a theorem for monotone inputs proves that negation.
-- source:
--   TCS-6598, Min-Plus Convolution Hypothesis, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6598. Ce Jin; Jaewoo Park; Barna Saha; Yinzhan Xu Deterministic Monotone Min-Plus Product and Convolution, ICALP 2026; introduction and monotone convolution theorem, distinguished from unrestricted convolution. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.119. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Word.lean (Atlas500.GroupC.WordRAM.TCS6598).

import Definitions.hex_f9.hex_6c.Def_TCS500_C_Word

theorem TCS500.Atlas.TCS6598 :
    Atlas500.GroupC.WordRAM.TCS6598 := by sorry
