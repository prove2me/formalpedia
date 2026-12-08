-- Prove2me | Theorems.hex_36.hex_87.Thm_TCS500_Atlas_TCS6574
-- name    : TCS500.Atlas.TCS6574
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:34.320479+00:00
-- url     : https://prove2.me/theorems/3687a061-1038-5c8f-b5a5-d3dba541e525
-- title:
--   Exact semidefinite feasibility in polynomial time (TCS-6574)
-- statement:
--   Does exact semidefinite feasibility belong to $\mathrm{P}$ in the ordinary Turing model? The input is an explicitly listed tuple of symmetric rational matrices
--
--
--   $$
--   A_0,A_1,\ldots,A_m\in\mathbb Q^{n\times n},\qquad n\ge1,\ m\ge0,
--
--   $$
--
--
--   and the required output is $1$ if and only if
--
--
--   $$
--   \exists x\in\mathbb R^m\quad A_0+\sum_{i=1}^{m}x_iA_i\succeq0.
--   $$
--
--
--   More precisely, do there exist one deterministic finite-program Turing machine $M$ and positive integers $a,d$ such that, for every input string of total binary encoding length $N$, $M$ halts within $a(N+1)^d$ steps and correctly decides the language defined below? Both matrix dimension and number of variables are unbounded input parameters. No numerical promise or approximation tolerance is supplied.
--
--   The input lists $n,m$ in binary and then all $(m+1)n^2$ entries of the matrices in row order. An entry is a signed binary integer numerator and a positive binary integer denominator, with fixed separators; separators and sign symbols have fixed binary encodings and count toward $N$. Numerators and denominators need not be relatively prime. All entries, including zeroes and both symmetric halves, are explicitly written; the input is not a circuit, oracle or abbreviated prescription for larger matrices. The language contains exactly the valid encodings with $n\ge1$, $m\ge0$, matching dimensions, symmetric matrices and a feasible real vector. Malformed strings, zero denominators and nonsymmetric matrix lists are rejected. Equivalent conventional explicit integer/list encodings differ only by polynomial overhead.
--
--   A real symmetric matrix $B$ is positive semidefinite, written $B\succeq0$, when $z^{\mathsf T}Bz\ge0$ for every $z\in\mathbb R^n$. Zero eigenvalues are allowed. The variable $x$ ranges over all real vectors, not only rational ones. For $m=0$, the sum is zero and the unique vector in $\mathbb R^0$ is feasible precisely when $A_0\succeq0$. For a valid general input, output $0$ means that no real feasible vector exists.
--
--   The computation model is a deterministic multitape Turing machine with fixed finite tape alphabets and one transition charged per time step. Input access, arithmetic on binary strings, intermediate computations, memory access and output are all charged. The algorithm has no oracle, advice, randomness or unit-cost operations on arbitrary exact real numbers. Its time constants are fixed independently of the matrices, their dimensions and their entries. The only output is the decision bit; it need not write a feasible point, an algebraic representation of one, an optimum value or an infeasibility certificate.
--
--   The domain includes feasible sets with empty interior, singular feasible matrices, unbounded feasible sets and infeasible affine matrix families at distance zero from the positive semidefinite cone. In particular, there is no positive-definite-feasibility promise, no known containing radius or interior ball, and no lower bound on conditioning or distance to feasibility. Strict feasibility would require a vector producing a positive definite matrix, meaning $z^{\mathsf T}Bz>0$ for every nonzero $z$; it is not assumed here. 'Exact' refers to the correct membership bit on every input, including these boundary cases, rather than to numerically accurate matrix entries.
--
--   Supply a complete mathematically correct proof checked in Lean of membership of this language in $\mathrm{P}$, or of its negation. An affirmative proof must give one deterministic algorithm and one universal polynomial bit-time bound, and prove that its decision agrees with real feasibility for every valid input, with rejection of invalid encodings. A negative proof must rule out every deterministic polynomial-time decider in this model. Failure of one numerical method, exponential size of an explicit witness, or a conditional hardness reduction with an unproved assumption is insufficient. A decision procedure may use arbitrary internal methods, but a guarantee for approximate feasibility, strictly feasible inputs, bounded regions or fixed dimensions does not establish the complete target.
-- source:
--   TCS-6574, Exact semidefinite feasibility in polynomial time, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6574. Motakuri Venkata Ramana An exact duality theory for semidefinite programming and its complexity implications, Mathematical Programming 77:129–162, April; publisher abstract read for the exact alternative and both model-specific complexity conclusions. Subscription full text was not retrieved; the current Pataki full preprint was read as well https://link.springer.com/article/10.1007/BF02614433. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Finite.lean (AtlasA.TCS6574).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS6574 :
    AtlasA.TCS6574 := by sorry
