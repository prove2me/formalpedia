-- Prove2me | Theorems.hex_24.hex_b4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_right
-- name    : OrthonormalBasis.norm_sq_eq_sum_sq_inner_right
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:13:02.265719+00:00
-- url     : https://prove2.me/theorems/24b47879-31c5-4247-bb51-8716bb448c75
-- title:
--   Orthonormal Basis: norm sq eq sum sq inner right
-- statement:
--   The source theorem `OrthonormalBasis.norm_sq_eq_sum_sq_inner_right` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LinearAlgebra.lean#L55-L59

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.PosDef



section mkContinuous₂

namespace LinearMap

variable {E F G 𝕜 : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] (f : E →ₗ[𝕜] F →ₗ[𝕜] G)

end LinearMap

end mkContinuous₂



open scoped InnerProductSpace

theorem OrthonormalBasis.norm_sq_eq_sum_sq_inner_right {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E) (x : E) :
    ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫_ℝ ^ 2 := by sorry
