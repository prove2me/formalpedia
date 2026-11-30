-- Prove2me | solution 1 for LinearMap.IsSymmetric.mul_norm_le_norm_shifted_comp_of_forall_mem_spectralSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:52:57.371456+00:00
-- url     : https://prove2.me/submissions/e6a46813-c88e-4da1-ac96-2213ca129b5f

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_91.hex_b2.Thm_LinearMap_IsSymmetric_mul_norm_le_norm_shifted_apply_of_mem_spectralSubspace
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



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
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {J : Set ℝ} {c r : ℝ}
    (hr : 0 ≤ r) (hJ : ∀ i : Fin n, hA.eigenvalues hn i ∈ J →
      r ≤ |hA.eigenvalues hn i - c|)
    (S : E →L[𝕜] E) (hS : ∀ x : E, S x ∈ hA.spectralSubspace hn J) :
    r * ‖S‖ ≤
      ‖(A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)).toContinuousLinearMap.comp S‖ := by
  by_cases hr0 : r = 0
  · simp [hr0]
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let T : E →ₗ[𝕜] E := A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)
  have hbound :
      ‖S‖ ≤ r⁻¹ * ‖T.toContinuousLinearMap.comp S‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (inv_nonneg.mpr hr) (norm_nonneg _)) ?_
    intro x
    have hexpand : r * ‖S x‖ ≤ ‖T (S x)‖ := by
      exact hA.mul_norm_le_norm_shifted_apply_of_mem_spectralSubspace hn hr hJ (hS x)
    have hop : ‖T (S x)‖ ≤ ‖T.toContinuousLinearMap.comp S‖ * ‖x‖ := by
      simpa [T] using (T.toContinuousLinearMap.comp S).le_opNorm x
    calc
      ‖S x‖ = r⁻¹ * (r * ‖S x‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hrpos.ne', one_mul]
      _ ≤ r⁻¹ * ‖T (S x)‖ :=
        mul_le_mul_of_nonneg_left hexpand (inv_nonneg.mpr hr)
      _ ≤ r⁻¹ * (‖T.toContinuousLinearMap.comp S‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left hop (inv_nonneg.mpr hr)
      _ = (r⁻¹ * ‖T.toContinuousLinearMap.comp S‖) * ‖x‖ := by
        ring
  calc
    r * ‖S‖ ≤ r * (r⁻¹ * ‖T.toContinuousLinearMap.comp S‖) :=
      mul_le_mul_of_nonneg_left hbound hr
    _ = ‖T.toContinuousLinearMap.comp S‖ := by
      rw [← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]
end LinearMap.IsSymmetric
