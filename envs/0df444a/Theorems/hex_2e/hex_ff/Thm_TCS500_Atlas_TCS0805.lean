-- Prove2me | Theorems.hex_2e.hex_ff.Thm_TCS500_Atlas_TCS0805
-- name    : TCS500.Atlas.TCS0805
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:25.964489+00:00
-- url     : https://prove2.me/theorems/2effd8c6-83ee-5959-8876-7871b1bb94d2
-- title:
--   Exact counting of linear extensions below base two (TCS-0805)
-- statement:
--   Does there exist a uniform deterministic algorithm $A$, constants $K>0$ and $1<c<2$, and an integer $n_0$, such that, for every $n\ge n_0$ and every partial order $P$ on $[n]$, $A$ outputs the exact number $e(P)$ of linear extensions using at most $Kc^n$ bit-cost random-access steps? It must also terminate correctly on every smaller valid input. There is no restriction on the width, height, dimension, sparsity or a graph parameter of $P$.
--
--   For $n\ge0$, let $[n]=\{1,\ldots,n\}$, with $[0]=\varnothing$. A partial order $\le_P$ is a reflexive, antisymmetric and transitive binary relation on $[n]$. The input consists of binary $n$ and its explicit $n\times n$ Boolean relation matrix in row-major order. A list of comparable pairs or a Hasse diagram can be converted to this representation in polynomial time. Invalid matrices may be rejected in polynomial time; the time bound ranges over valid posets.
--
--   A linear extension is a permutation $(v_1,\ldots,v_n)$ of the distinct labels such that $x\le_P y$ and $x\ne y$ imply that $x$ precedes $y$. The integer $e(P)$ counts these permutations. Elements with identical comparabilities remain distinct. The empty poset has one linear extension, and $1\le e(P)\le n!$ for every finite poset. The required algorithm outputs this exact integer in binary; a sample, relative approximation or count modulo one prime is insufficient.
--
--   Use a uniform deterministic random-access machine with finite binary-string registers. Reading and writing a register charges for its address and data bits. Comparisons, Boolean operations, shifts and elementary integer arithmetic charge for all operand and output bits using standard polynomial bit-cost arithmetic algorithms. No arithmetic on arbitrarily large integers is a unit-cost operation. Time includes reading the input and writing the output, and is worst-case over all $n$-element input posets. There is no additional polynomial-space requirement. This makes the source's exponential-time convention explicit; the reviewed construction uses polynomial-bit addresses and counters and polynomial work per state.
--
--   The constants $K,c,n_0$ and the finite algorithm are fixed before the input is chosen. A bound $O(b^n n^d)$ with fixed $b<2$ and $d$ answers the question: any fixed $c$ between $\max\{1,b\}$ and two absorbs the polynomial factor for sufficiently large $n$. A $2^{n-o(n)}$ bound does not suffice. The task asks for existence of a strict constant-base improvement, not determination of the optimal base. The second question in the same source passage, about treewidth of the Hasse diagram, is distinct.
--
--   A complete Lean-checked affirmative answer must specify one algorithm and prove exact correctness and termination for every finite input poset, together with the uniform worst-case bound for fixed $c<2$ in the stated model. A negative answer must prove the full negation of this existence claim. This is an algorithm-existence proposition requiring exact output; numerical benchmark tolerance does not replace exact counting by approximation. A citation or finite collection of tests is not a substitute for the Lean theorem.
-- source:
--   TCS-0805, Exact counting of linear extensions below base two, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0805. Mikko Koivisto Exponential Algorithms: Algorithms and Complexity Beyond Polynomial Time, Dagstuhl Seminar 13331, §6.13, printed p. 67: first question, exact counting with exponential base below two https://doi.org/10.4230/DagRep.3.8.40. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Streams.lean (Atlas500.GroupC.TCS0805).

import Definitions.hex_7b.hex_22.Def_TCS500_C_Algorithms

theorem TCS500.Atlas.TCS0805 :
    Atlas500.GroupC.TCS0805 := by sorry
