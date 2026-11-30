-- Prove2me | Theorems.hex_3a.hex_85.Thm_LinearMap_IsSymmetric_spectral_decomposition_toMatrix
-- name    : LinearMap.IsSymmetric.spectral_decomposition_toMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:40.15628+00:00
-- url     : https://prove2.me/theorems/3a857f15-7215-50df-a0f7-37c6999d7b39
-- title:
--   Is Symmetric: spectral decomposition to Matrix
-- statement:
--   Matrix-form spectral decomposition for a self-adjoint operator, in the orthonormal eigenbasis
--   provided by Mathlib. This is the linear-map analogue of HDP Remark 4.1.3's diagonal matrix form.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1309-L1313
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1309-L1313

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

theorem LinearMap.IsSymmetric.spectral_decomposition_toMatrix {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) :
    letI b := (hT.eigenvectorBasis hn).toBasis
    T.toMatrix b b = Matrix.diagonal (RCLike.ofReal ∘ hT.eigenvalues hn) := by sorry
