-- Prove2me | Theorems.hex_2c.hex_7d.Thm_QAlgorithms_Papers_Independent_Intakenext100_P07_aep_direct
-- name    : QAlgorithms.Papers.Independent.Intakenext100.P07.aep_direct
-- status  : Open
-- author  : @Gohan
-- created : 2026-10-31T04:31:16.42157+00:00
-- url     : https://prove2.me/theorems/2c7d5670-3adb-430c-a3a2-68a890d5cc36
-- title:
--   6.24
-- statement:
--   All quantum systems below are finite-dimensional complex Hilbert spaces of positive dimension, and logarithms are binary. A normalized state is positive semidefinite with trace one; a subnormalized state has trace at most one. Marginals are partial traces. Here $F$ is squared algebraic fidelity, $F_*$ is squared generalized fidelity, $P=\sqrt{1-F_*}$ is purified distance, and $\Delta(\rho,\tau)=\max_{0\le M\le I}|\operatorname{Tr}((\rho-\tau)M)|$. The symbols $H_{\min}$ and $H_{\max}$ denote conditional min- and max-entropy, with values $+\infty$ and $-\infty$ at zero. Smoothing optimizes over all subnormalized states in the purified-distance ball; every entropy radius satisfies $0\le\varepsilon<\sqrt{\operatorname{Tr}\rho}$.
--
--   For normalized ρ_AB and 0<ε<1, the regularized smooth min-entropy limit is ≥H(A|B), and the regularized smooth max-entropy limit is ≤H(A|B). State existence of both limits as printed.
--
--   $$
--   \lim_n\frac1n H_{\min}^{\varepsilon}(A^n|B^n)\ge H(A|B),\qquad\lim_n\frac1n H_{\max}^{\varepsilon}(A^n|B^n)\le H(A|B).
--   $$
--
--   This result records the source’s operational or structural relation, with the stated endpoint and attainment clauses retained.
-- source:
--   Quantum Information Processing with Finite Resources -- Mathematical Foundations, arXiv:1504.00233v5, PDF p. 110, 6.24

import Definitions.hex_a9.hex_94.Def_QAlgorithms_Papers_Independent_Intakenext100_P07

noncomputable section

open Filter

open scoped BigOperators Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator Topology

namespace QAlgorithms.Papers.Independent.Intakenext100.P07

attribute [local instance] Classical.propDecidable Classical.decEq

variable {I J A B C D X Y Z : Type*}

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

variable [Fintype Z] [DecidableEq Z]

/-- NODE paper:1504.00233#6.24
6.24, arXiv:1504.00233v5, PDF p.110. -/
theorem aep_direct [Nonempty A] [Nonempty B] (r : paperMat (A × B)) (hr : IsDensityMatrix r)
    (e : ℝ) (he : 0 < e) (he1 : e < 1) :
    (∃ L : EReal, Tendsto (minRate r e) atTop (nhds L) ∧ (conditionalVN r:EReal) ≤ L) ∧
    (∃ L : EReal, Tendsto (maxRate r e) atTop (nhds L) ∧ L ≤ (conditionalVN r:EReal)) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P07

end
