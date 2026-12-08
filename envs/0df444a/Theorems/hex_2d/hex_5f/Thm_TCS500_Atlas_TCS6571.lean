-- Prove2me | Theorems.hex_2d.hex_5f.Thm_TCS500_Atlas_TCS6571
-- name    : TCS500.Atlas.TCS6571
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:38.317624+00:00
-- url     : https://prove2.me/theorems/2d5f53ec-86e9-5134-a838-1b24ecd18bcb
-- title:
--   Hilbert’s tenth problem over the rationals (TCS-6571)
-- statement:
--   Does there exist one deterministic Turing machine $A$ that, on every input encoding a polynomial $f\in\mathbb Z[X_1,\ldots,X_m]$ with $m\geq1$, halts and outputs YES exactly when
--
--   $$
--   \exists(q_1,\ldots,q_m)\in\mathbb Q^m\quad f(q_1,\ldots,q_m)=0,
--   $$
--
--    and outputs NO otherwise? The number of variables, degree and coefficients are unrestricted finite input data, and there is no time or space efficiency requirement.
--
--   The field $\mathbb Q$ consists of exact fractions $a/b$, with $a\in\mathbb Z$ and $b\in\mathbb Z_{>0}$, identifying fractions of the same value; addition and multiplication are the usual exact field operations. A polynomial input describes $f=\sum_{j=1}^{r}a_j\prod_{i=1}^{m}X_i^{e_{ji}}$, with $r\geq0$, $a_j\in\mathbb Z$ and $e_{ji}\in\mathbb N=\{0,1,2,\ldots\}$. Repeated monomials and zero coefficients are allowed. The empty sum is the zero polynomial and $X_i^0=1$, including when evaluating at zero. Constants are represented with all exponents zero. A rational zero is any tuple in $\mathbb Q^m$ giving exact value zero; there is no bound on its numerators or denominators and no integrality restriction.
--
--   Use the following explicit effective binary encoding. For $u\geq0$, let $\operatorname{code}(u)=1^b0\operatorname{bin}(u+1)$, where the binary expansion has $b$ bits and no leading zeroes. Encode an integer $a$ by a sign bit followed by $\operatorname{code}(|a|)$, with 0 denoting a nonnegative integer and 1 a negative integer; negative zero is invalid. A complete input is $\operatorname{code}(m)\operatorname{code}(r)$, followed for each $j=1,\ldots,r$ by the signed code of $a_j$ and $\operatorname{code}(e_{j1}),\ldots,\operatorname{code}(e_{jm})$, with no trailing bits. Require $m\geq1$. The machine halts and outputs NO on every malformed encoding.
--
--   The algorithm is a single finite deterministic multitape Turing-machine program with a finite tape alphabet, ordinary discrete transitions and unbounded work tapes, without advice or an oracle. On every input it must halt after finitely many transitions; its running time need not satisfy a polynomial, elementary or other prescribed bound. Its program is independent of $m,r$, all degrees and all coefficients. The input supplies only the polynomial, without additional height-comparison predicates or a promise of solvability. The question concerns decision of existence; a YES output need not itself contain a rational tuple.
--
--   Provide a complete Lean-verified proof of the existence proposition or its logical negation. A positive answer must specify one effective algorithm and prove termination and exact correctness on every polynomial in the stated domain, together with rejection of invalid input. A negative answer must prove that no such total correct Turing machine exists. Recognizing only polynomials that have a rational zero, excluding polynomial-time algorithms, or proving undecidability for equations with integer-constrained unknowns or added predicates does not establish the required negation. Any conditional result must be identified as conditional and does not alone settle this unconditional question.
-- source:
--   TCS-6571, Hilbert’s tenth problem over the rationals, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6571. Bjorn Poonen Hilbert’s Tenth Problem over Rings of Number-Theoretic Interest, Arizona Winter School notes dated 28 February 2003; §2–4, Definition 3.1, §12.1 Proposition 12.1 and §12.2, printed pages 1–3 and 10–12. Original source, total-decision model and rational-point interpretation checked. https://math.mit.edu/~poonen/papers/aws2003.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Arithmetic.lean (TCS500.Full.D.rationalHilbert10).

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations

theorem TCS500.Atlas.TCS6571 :
    TCS500.Full.D.rationalHilbert10 := by sorry
