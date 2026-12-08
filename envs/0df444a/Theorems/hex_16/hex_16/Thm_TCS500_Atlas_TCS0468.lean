-- Prove2me | Theorems.hex_16.hex_16.Thm_TCS500_Atlas_TCS0468
-- name    : TCS500.Atlas.TCS0468
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:37.007148+00:00
-- url     : https://prove2.me/theorems/1616185d-eed6-5db2-9542-3ec81f76b9e7
-- title:
--   Linear-time LZ77 pattern matching (TCS-0468)
-- statement:
--   For every fixed integer $c\ge1$, do there exist constants $K\ge1$, an integer $B\ge c+8$, and one uniform deterministic algorithm $A$ with the following property? Given any valid $z$-phrase LZ77 representation of a text $T$ of length $N\ge1$, and an explicit nonempty pattern $P$ of length $m$, with symbols in $\{1,\ldots,(z+m)^c\}$, the algorithm decides whether $P$ occurs contiguously in $T$ using at most $K(z+m)$ word-RAM instructions and $K(z+m)$ working words. Self-referential copy phrases are allowed, the word size is $w=B\lceil\log_2(N+m+2)\rceil$, and all preprocessing is included.
--
--   The input contains $z,N,m$, an array of $z\ge1$ phrase descriptors, and the $m\ge1$ pattern symbols. Each descriptor occupies three words: a type tag and two integer fields. A literal descriptor $(\mathrm{literal},a,0)$ appends the single symbol $a$. A copy descriptor $(\mathrm{copy},s,\ell)$ has $\ell\ge1$. If the next text position is $p$, it requires $1\le s<p$ and appends $\ell$ symbols sequentially, setting $T[p+j]=T[s+j]$ for $j=0,\ldots,\ell-1$. The source position is always earlier than the destination, so it may refer to a symbol generated earlier in this same phrase. The copied interval need not end before $p$. After all phrases the length is exactly $N$. All literal and pattern symbols belong to the displayed alphabet. These conditions are input promises; no greedy or minimum-size parse is promised. In particular, $z\le N$.
--
--   The required output is one bit, equal to one exactly when some $i$ with $1\le i\le N-m+1$ satisfies $T[i+j]=P[j+1]$ for every $0\le j<m$. If $m>N$, it is zero. Occurrences may cross any phrase boundaries or lie inside an overlapping copy. The algorithm need not report positions or enumerate occurrences.
--
--   Use a sequential random-access machine with one fixed finite program, word-sized registers and addressed cells. A word stores an unsigned $w$-bit integer. Unit-cost operations are a read or write, comparison, branch, addition, subtraction and multiplication modulo $2^w$, integer quotient and remainder with a nonzero divisor, bitwise Boolean operations and logical shifts; shifts by at least $w$ give zero. Addresses fit in a word. Division is expressly allowed. There is no randomness, advice, oracle, quantum operation or unit-cost operation on an unbounded integer. Multiword calculations must be performed with charged word instructions.
--
--   The supplied compressed representation and explicit pattern are read-only input arrays. Working space counts every other word retained by the algorithm, including copies, tables, indexes and intermediate representations. Time counts reading the input and building any auxiliary representation. There is no separately supplied uncompressed text, grammar, text-access oracle or precomputed index. The larger word size reflects positions in the potentially very long decoded text, not permission to perform uncharged decompression.
--
--   The quantifier order is $\forall c\,\exists(K,B,A)\,\forall(T\text{ represented by its supplied parse},P)$. The finite program and constants may depend on the fixed alphabet exponent $c$, but not on $N,z,m$, the phrase contents or the pattern. They must satisfy the bounds on every valid input.
--
--   Give a complete mathematically correct Lean-checked proof of this existence proposition or its logical negation. A positive answer must implement the decision procedure uniformly in the specified word RAM and prove its correctness, worst-case time and working-space bounds for every permitted parse and pattern. A negative answer must rule out the stated algorithms in this model; a conditional lower bound is only a conditional result.
--
--   Time linear in the decoded length $N$, or in the size of a supplied or newly constructed grammar that can exceed $z$, does not meet the target. Neither does an uncharged preprocessing phase. A lower bound for a model lacking integer division does not refute this proposition.
-- source:
--   TCS-0468, Linear-time LZ77 pattern matching, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0468. Paweł Gawrychowski (problem contributor); Michael A. Bender, John Iacono, László Kozma and Eva Rotenberg (editors) Adaptive and Scalable Data Structures, Seminar 25191, 4–9 May 2025; §5.4, first question, p.17 https://doi.org/10.4230/DagRep.15.5.1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/WordStrings.lean (TCS500.Full.D.lzMatch).

import Definitions.hex_23.hex_24.Def_TCS500_D_Strings

theorem TCS500.Atlas.TCS0468 :
    TCS500.Full.D.lzMatch := by sorry
