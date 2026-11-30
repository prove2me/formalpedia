-- Prove2me | Theorems.hex_45.hex_20.Thm_LinearMap_finrank_range_eckartYoungMirskyApproximant_eq_of_le_finrank_range
-- name    : LinearMap.finrank_range_eckartYoungMirskyApproximant_eq_of_le_finrank_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:31.582328+00:00
-- url     : https://prove2.me/theorems/452097a2-5fdc-5e92-b1b9-4ad7d1761300
-- title:
--   Linear Map: finrank range eckart Young Mirsky Approximant eq of le finrank range
-- statement:
--   If `k` is at most the rank of `T`, then the Eckart-Young-Mirsky truncation has rank exactly `k`.
--   This is the rank-exact version needed for HDP Theorem 4.1.13, where `n` denotes the number of
--   nonzero singular values rather than the ambient domain dimension.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L163-L223
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L163-L223

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem LinearMap.finrank_range_eckartYoungMirskyApproximant_eq_of_le_finrank_range
    (T : E →ₗ[𝕜] F) {d k : ℕ} (hd : finrank 𝕜 E = d)
    (hkdim : k ≤ d) (hk : k ≤ finrank 𝕜 T.range) :
    finrank 𝕜 (T.eckartYoungMirskyApproximant hd hkdim).range = k := by sorry
