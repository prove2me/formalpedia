-- Prove2me | solution 1 for Gleason.ProjectionPackage.ext_parallelogram
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:30.52626+00:00
-- url     : https://prove2.me/submissions/a5fcb150-544d-4e8a-be53-ff9cd7a98ca2

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_a4.hex_22.Thm_Gleason_orthonormal_pair_iff
public import Theorems.hex_68.hex_bc.Thm_Gleason_ProjectionPackage_ext_zero
public import Theorems.hex_6d.hex_88.Thm_Gleason_ProjectionPackage_norm_inv_smul_self
public import Theorems.hex_2e.hex_03.Thm_Gleason_ProjectionPackage_ext_smul
public import Theorems.hex_b6.hex_e0.Thm_Gleason_ProjectionPackage_ext_parallelogram_plane
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.invSqrtTwo_re
attribute [local simp] Gleason.invSqrtTwo_im
attribute [local simp] Gleason.conj_invSqrtTwo
attribute [local simp] Gleason.ProjectionPackage.ext_zero

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution (hreg : IsRealPlaneRegular OP.frame) (u v : EuclideanSpace ℂ (Fin N)) :
    OP.ext (u + v) + OP.ext (u - v) = 2 * OP.ext u + 2 * OP.ext v := by
  rcases eq_or_ne u 0 with rfl | hu
  · have hneg : OP.ext (-v) = OP.ext v := by
      have := OP.ext_smul (-1) v
      simpa using this
    simp [hneg]
    ring
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖u‖ := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℂ (Fin N), x = ((r⁻¹ : ℝ) : ℂ) • u := ⟨_, rfl⟩
  have hun : 0 < r := hr ▸ norm_pos_iff.mpr hu
  have hxn : ‖x‖ = 1 := by rw [hx, hr]; exact norm_inv_smul_self hu
  have hux : u = ((r : ℝ) : ℂ) • x := by
    rw [hx, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hun.ne', Complex.ofReal_one,
      one_smul]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ⟪x, v⟫_ℂ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℂ (Fin N), w = v - c • x := ⟨_, rfl⟩
  have hxw : ⟪x, w⟫_ℂ = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hxn, hc]
    simp
  rcases eq_or_ne w 0 with hw0 | hw0
  · -- `v` is a multiple of `u`: pure homogeneity
    have hv : v = c • x := by
      rw [hw] at hw0
      exact sub_eq_zero.mp hw0
    have e1 : u + v = (((r : ℝ) : ℂ) + c) • x := by rw [hv, hux, add_smul]
    have e2 : u - v = (((r : ℝ) : ℂ) - c) • x := by rw [hv, hux, sub_smul]
    rw [e1, e2, hv, hux, OP.ext_smul, OP.ext_smul, OP.ext_smul, OP.ext_smul]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · obtain ⟨s', hs'⟩ : ∃ s' : ℝ, s' = ‖w‖ := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℂ (Fin N), y = ((s'⁻¹ : ℝ) : ℂ) • w := ⟨_, rfl⟩
    have hwn : 0 < s' := hs' ▸ norm_pos_iff.mpr hw0
    have hyn : ‖y‖ = 1 := by rw [hy, hs']; exact norm_inv_smul_self hw0
    have hxy : Orthonormal ℂ ![x, y] := by
      rw [orthonormal_pair_iff]
      refine ⟨hxn, hyn, ?_⟩
      rw [hy, inner_smul_right, hxw, mul_zero]
    have hwy : w = ((s' : ℝ) : ℂ) • y := by
      rw [hy, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hwn.ne', Complex.ofReal_one,
        one_smul]
    have hv : v = c • x + ((s' : ℝ) : ℂ) • y := by
      rw [← hwy, hw]; abel
    have e1 : u + v = (((r : ℝ) : ℂ) + c) • x + ((s' : ℝ) : ℂ) • y := by
      rw [hux, hv, add_smul]; abel
    have e2 : u - v = (((r : ℝ) : ℂ) - c) • x + (-((s' : ℝ) : ℂ)) • y := by
      rw [hux, hv, sub_smul, neg_smul]; abel
    have key := OP.ext_parallelogram_plane hreg hxy ((r : ℝ) : ℂ) 0 c ((s' : ℝ) : ℂ)
    rw [zero_add, zero_sub, zero_smul, add_zero] at key
    rw [e1, e2, key]
    conv_rhs => rw [hux, hv]
end Gleason.ProjectionPackage
