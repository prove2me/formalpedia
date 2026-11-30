-- Prove2me | Theorems.hex_13.hex_76.Thm_QMatVecLB_CO2_witness_orth
-- name    : QMatVecLB.CO2.witness_orth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:33.678129+00:00
-- url     : https://prove2.me/theorems/1376c506-c700-5446-923f-2098522bb7bf
-- title:
--   The witness is orthogonal to rank-deficient views
-- statement:
--   Let $\nu\in\mathbb R^n$ be a unit vector and let $T:\mathbb R^{n\times n}\to\mathbb C$ be bounded and measurable with
--   $$T(A)=T\big((I-\nu\nu^{\mathsf T})A\big)\qquad\text{for all }A,$$
--   that is, $T$ does not depend on the component $\nu^{\mathsf T}A$. If $A$ has independent $N(0,1)$ entries and $q$ is the dual witness $q(A)=\int_0^\infty\det(A^{\mathsf T}A-tI)e^{-t}\,dt$, then
--   $$\mathbb E\big[q(A)\,T(A)\big]=0 .$$
--
--   This is the dual-witness property (Definition 3.2 / Lemma 3.3 of the source): $q$ annihilates every statistic that sees $A$ only through fewer than $n$ linear functionals $x^{\mathsf T}A$.
-- source:
--   Childs, Quantum lower bounds for convex optimization and real matrix-vector query problems (STOC 2027 submission 252), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/252.pdf, Lemma 3.1, Definition 3.2 and Lemma 3.3 (dual witness orthogonal to low-rank Fourier support)

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core

open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false

namespace QMatVecLB.CO2

theorem witness_orth {n : ℕ} (ν : Fin n → ℝ) (hν : ∑ i, ν i ^ 2 = 1)
    (T : RMat n → ℂ) (hT : Measurable T) (hTb : ∃ C : ℝ, ∀ A, ‖T A‖ ≤ C)
    (hTinv : ∀ A, T A = T ((1 - Matrix.vecMulVec ν ν) * A)) :
    ∫ A, (witness A : ℂ) * T A ∂gaussMat n = 0 := by sorry

end QMatVecLB.CO2
