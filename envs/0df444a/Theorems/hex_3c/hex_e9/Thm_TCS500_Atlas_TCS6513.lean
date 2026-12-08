-- Prove2me | Theorems.hex_3c.hex_e9.Thm_TCS500_Atlas_TCS6513
-- name    : TCS500.Atlas.TCS6513
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:26.641413+00:00
-- url     : https://prove2.me/theorems/3ce9f5e9-e28c-577e-b8d5-48800ad0f5b3
-- title:
--   Constant-factor approximation of the smallest grammar (TCS-6513)
-- statement:
--   Do there exist absolute constants $C\ge1$, $K\ge1$, an integer $d\ge1$, and one uniform deterministic algorithm $A$ such that, for every $n\ge1$ and explicitly supplied string $s\in\{1,\ldots,n\}^n$, the algorithm outputs an acyclic grammar $G$ generating exactly $s$, with
--
--
--   $$
--
--   |G|\le C\,g^*(s),
--
--   $$
--
--
--   in at most $K(L(s)+1)^d$ Turing-machine bit steps? Here $|G|$ is the total number of terminal and nonterminal occurrences on all right-hand sides, $g^*(s)$ is the minimum such size among grammars generating $s$, and $L(s)$ is the explicit binary input length.
--
--   A permitted grammar consists of ordered nonterminals $X_1,\ldots,X_r$, one production $X_j\to\alpha_j$ per nonterminal, and start nonterminal $X_r$. Each $\alpha_j$ is a finite nonempty sequence whose entries are terminals from $\{1,\ldots,n\}$ or references to $X_i$ with $i<j$. Every nonterminal is reachable from the start. The order makes the dependency graph acyclic, and each variable has exactly one expansion into terminals. The expansion of $X_r$ must equal $s$, symbol for symbol. There are no alternatives, cycles, empty productions, reversal instructions, iteration instructions or extra generated strings. Right-hand sides may have arbitrary positive length; they need not be binary concatenations.
--
--   The size is $|G|=\sum_{j=1}^r|\alpha_j|$. Every occurrence of a terminal or a referenced nonterminal contributes one unit, even when the same entry occurs repeatedly. This counts neither just the number of productions nor the binary description length. A repeated block written many times on a right-hand side is charged for each occurrence; a run-length exponent is not a substitute. The optimum $g^*(s)$ ranges over all permitted grammars, independently of the algorithm. It exists and satisfies $1\le g^*(s)\le n$, since one production containing $s$ is permitted. Ordering the acyclic dependencies and removing unreachable rules does not change the optimal value.
--
--   For definiteness, let $\operatorname{code}(a)$, $a\ge0$, consist of $1^b0$ followed by the $b$-bit binary representation of $a+1$, where $b=\lfloor\log_2(a+1)\rfloor+1$. The input is $\operatorname{code}(n)$, followed by the $n$ symbols, each in $\lceil\log_2(n+1)\rceil$ bits. Its full length is $L(s)$. The alphabet is not required to have a fixed size, and symbols not used by $s$ are allowed in the ambient alphabet.
--
--   The output explicitly lists $r$, then for each production its right-hand-side length and all its entries. Lengths and identifiers use the same self-delimiting code, and each entry has a one-bit terminal/nonterminal tag. The start is $X_r$. Writing this entire binary output counts toward runtime. The approximation inequality still uses the stated symbol-occurrence size, not the number of output bits.
--
--   The computational model is a fixed finite deterministic multitape Turing machine with finite tape alphabets, read-only binary input, initially blank work tapes and a binary output tape. Each step reads or writes the cells under its heads and moves each head at most one cell. All parsing, preprocessing, computation and output writing are charged. There is no advice, oracle, randomness, quantum computation or unit-cost arithmetic on unbounded integers. No separate workspace bound is imposed. Malformed inputs may be rejected in polynomial time.
--
--   The quantifier order is $\exists(C,K,d,A)\,\forall n\,\forall s$. The approximation factor and runtime exponent cannot depend on string length, alphabet size, repetition pattern or optimum grammar size. The task is to produce a grammar, not only estimate its minimum size. Exact optimization and approximation arbitrarily close to one are stronger targets than required here.
--
--   Give a complete mathematically correct Lean-checked proof of the displayed existence proposition or its logical negation. A positive proof must construct one deterministic polynomial-time algorithm and prove its grammar is valid and within one fixed factor of the optimum for every allowed string. A negative proof must rule out every fixed constant factor and polynomial-time algorithm unconditionally. A theorem under $\mathrm{P}\ne\mathrm{NP}$ or another unproved hypothesis must be identified as conditional and does not alone prove the logical negation.
--
--   Hardness of exact optimization, a PTAS, or some small approximation constants does not refute all constant factors. An empirical bound, a guarantee only for a restricted string family, or a lower bound for one particular compressor does not decide the proposition. A proof in a different grammar-size convention must justify its transfer to the convention stated here.
-- source:
--   TCS-6513, Constant-factor approximation of the smallest grammar, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6513. Katrin Casel; Henning Fernau; Serge Gaspers; Benjamin Gras; Markus L. Schmid On the Complexity of the Smallest Grammar Problem over Fixed Alphabets, Online 13 November 2020; §2, grammar conventions; §6.2, Open Problem 2 https://doi.org/10.1007/s00224-020-10013-w. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Strings.lean (TCS500.Full.D.smallestGrammar).

import Definitions.hex_68.hex_d0.Def_TCS500_D_Structures

theorem TCS500.Atlas.TCS6513 :
    TCS500.Full.D.smallestGrammar := by sorry
