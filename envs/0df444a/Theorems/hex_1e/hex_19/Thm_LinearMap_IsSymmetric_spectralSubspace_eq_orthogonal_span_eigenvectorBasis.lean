-- Prove2me | Theorems.hex_1e.hex_19.Thm_LinearMap_IsSymmetric_spectralSubspace_eq_orthogonal_span_eigenvectorBasis
-- name    : LinearMap.IsSymmetric.spectralSubspace_eq_orthogonal_span_eigenvectorBasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:49.795725+00:00
-- url     : https://prove2.me/theorems/1e19bedf-b998-50df-817c-70f64b1a687d
-- title:
--   Is Symmetric: spectral Subspace eq orthogonal span eigenvector Basis
-- statement:
--   If a selected eigenvalue set contains all basis vectors except `k`, and excludes `k`, then its
--   spectral subspace is the orthogonal complement of the `k`th eigendirection.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L300-L319
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L300-L319

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}

theorem LinearMap.IsSymmetric.spectralSubspace_eq_orthogonal_span_eigenvectorBasis {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {I : Set ℝ} {k : Fin n}
    (hk_not : hA.eigenvalues hn k ∉ I)
    (hmem : ∀ j : Fin n, j ≠ k → hA.eigenvalues hn j ∈ I) :
    hA.spectralSubspace hn I = (𝕜 ∙ hA.eigenvectorBasis hn k)ᗮ := by sorry
