-- Prove2me | Theorems.hex_3b.hex_22.Thm_TCS500_Atlas_TCS6974
-- name    : TCS500.Atlas.TCS6974
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:36.127646+00:00
-- url     : https://prove2.me/theorems/3b22017c-d9c2-56d1-afd0-14358424dade
-- title:
--   General Formula-SAT with a fixed exponential saving (TCS-6974)
-- statement:
--   Do there exist a rational constant $\varepsilon\in(0,1)$, constants $K\ge1$, an integer $d\ge1$, and one uniform deterministic algorithm $A$ such that every explicitly given Boolean formula $F$ over AND, OR and NOT is correctly decided for satisfiability in at most
--
--
--   $$
--
--   K\,2^{(1-\varepsilon)n(F)}\bigl(N(F)+1\bigr)^d
--
--   $$
--
--
--   Turing-machine bit steps? Here $n(F)$ is the number of distinct variables occurring in $F$, $N(F)$ is its full binary encoding length, and no restriction is placed on its size or depth. The same algorithm, positive saving and constants must work for every formula.
--
--   Use the explicit [SAT formula tree](https://vaclavrozhon.github.io/atlas/definitions.html#sat), with binary AND and OR, unary NOT and constants 0 and 1. All declared variables $x_1,\ldots,x_n$ must occur, and $n=0$ is permitted. The input permits repeated occurrences, arbitrary depth and arbitrary negations. Every occurrence is written in full.
--
--   The output is one bit indicating whether an assignment makes the root true. A formula with no variables has its ordinary Boolean constant value.
--
--   Use the [self-delimiting integer code](https://vaclavrozhon.github.io/atlas/definitions.html#sat-encoding). Begin with $\operatorname{code}(n)$, then traverse the tree in preorder. Each node has a three-bit tag specifying constant zero, constant one, variable, NOT, AND or OR. A variable tag is followed by $\operatorname{code}(i)$, $1\le i\le n$; other tags determine their arity and have no extra payload. There must be exactly one complete tree, no unused tags or trailing bits, and all declared variables must occur. The full length of this encoding is $N(F)$. This includes every copy of a repeated subexpression. A succinct generator, truth-table oracle or circuit with shared gates is not an alternative input encoding.
--
--   The algorithm is one fixed finite deterministic multitape Turing machine with a read-only input tape, finitely many initially blank work tapes and finite tape alphabets. One transition reads or writes only the cells under its heads and moves each head by at most one cell; its cost is one bit step up to a fixed machine-dependent factor. It halts on every input, rejects malformed encodings in polynomial time in their length and returns the exact satisfiability answer for every valid formula. Parsing, input access, preprocessing and internal computation are included in the runtime. There is no advice, randomness, oracle, quantum computation or unit-cost arithmetic on unbounded integers. No separate workspace restriction is imposed.
--
--   The quantifier order is $\exists(\varepsilon,K,d,A)\,\forall F$. In particular, neither the exponent saving nor the polynomial exponent may deteriorate with formula size, depth, variable-occurrence count or a chosen size bound. The target includes formulas of every polynomial size as well as larger explicit formulas; their input length remains charged through the displayed factor. For a fixed polynomial relation $N\le n^q$, any polynomial overhead is absorbed into a smaller fixed exponential saving for sufficiently large $n$, but no separate size-dependent algorithm is substituted for the single program demanded here.
--
--   Exhaustive evaluation gives a bound $2^n\operatorname{poly}(N)$. The question asks to replace its exponential base by some fixed smaller value. A bound $2^{n-n^\alpha}\operatorname{poly}(N)$, $0<\alpha<1$, or a polynomial-factor improvement over $2^n$ does not meet the target: its saving divided by $n$ tends to zero. No particular numerical saving is prescribed. Restricting $\varepsilon$ to rational values in $(0,1)$ preserves existence of a positive fixed saving.
--
--   Give a complete mathematically correct Lean-checked proof of the displayed existence proposition or its logical negation. A positive proof must supply an exact deterministic decision algorithm and a fixed positive saving valid for every allowed formula, with all input and computation costs counted. A negative proof must rule out all algorithms and constants in the proposition unconditionally; a lower bound assuming SETH, ETH or another unproved hardness hypothesis is only a conditional result.
--
--   Results restricted to fixed clause width, bounded variable occurrences, linear-size or subcubic-size formulas do not establish the universal positive answer. A counting algorithm could establish it only if it satisfies the full stated size, time and machine requirements. There is no additive numerical tolerance or minimum required saving of one hundredth.
-- source:
--   TCS-6974, General Formula-SAT with a fixed exponential saving, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6974. Lance Fortnow The Status of the P versus NP Problem, Section 5.1, Brute Force, PDF p.3; qualitative general-formula discussion https://lance.fortnow.com/papers/files/pnp-cacm.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Machines.lean (Atlas500.GroupC.TCS6974).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS6974 :
    Atlas500.GroupC.TCS6974 := by sorry
