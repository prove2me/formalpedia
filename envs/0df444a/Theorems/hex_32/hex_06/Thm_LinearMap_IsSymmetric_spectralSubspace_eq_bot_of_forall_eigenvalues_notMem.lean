-- Prove2me | Theorems.hex_32.hex_06.Thm_LinearMap_IsSymmetric_spectralSubspace_eq_bot_of_forall_eigenvalues_notMem
-- name    : LinearMap.IsSymmetric.spectralSubspace_eq_bot_of_forall_eigenvalues_notMem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:46.27808+00:00
-- url     : https://prove2.me/theorems/32064432-a751-5f08-a21f-2bac2b5fbe19
-- title:
--   Is Symmetric: spectral Subspace eq bot of forall eigenvalues not Mem
-- statement:
--   If no eigenvalue is selected by `I`, then the corresponding spectral subspace is trivial.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L278-L294
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L278-L294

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

theorem LinearMap.IsSymmetric.spectralSubspace_eq_bot_of_forall_eigenvalues_notMem {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {I : Set ℝ}
    (hnot : ∀ i : Fin n, hA.eigenvalues hn i ∉ I) :
    hA.spectralSubspace hn I = ⊥ := by sorry
