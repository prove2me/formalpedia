-- Prove2me | solution 1 for Gleason.ProjectionPackage.frame_plane_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:33:47.647675+00:00
-- url     : https://prove2.me/submissions/b74d2a34-9699-4015-8a10-f7b70d79b0b8

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_b1.hex_96.Thm_Gleason_orthonormal_pair_smul
public import Theorems.hex_c1.hex_45.Thm_Gleason_ProjectionPackage_crossTerm_phase
public import Theorems.hex_c2.hex_73.Thm_Gleason_ProjectionPackage_frame_smul
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.invSqrtTwo_re
attribute [local simp] Gleason.invSqrtTwo_im
attribute [local simp] Gleason.conj_invSqrtTwo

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
theorem _root_.solution (hreg : IsRealPlaneRegular OP.frame) {x y : EuclideanSpace ℂ (Fin N)}
    (hxy : Orthonormal ℂ ![x, y]) {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    OP.frame (a • x + b • y)
      = OP.frame x * ‖a‖ ^ 2 + OP.frame y * ‖b‖ ^ 2 + 2 * (conj a * b * OP.planeCoeff x y).re := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : ‖b‖ = 1 := by
      have : ‖b‖ ^ 2 = 1 := by simpa using hab
      nlinarith [norm_nonneg b]
    simp [OP.frame_smul hb, hb]
  rcases eq_or_ne b 0 with rfl | hb
  · have ha1 : ‖a‖ = 1 := by
      have : ‖a‖ ^ 2 = 1 := by simpa using hab
      nlinarith [norm_nonneg a]
    simp [OP.frame_smul ha1, ha1]
  -- the phase `c = conj a / |a|` normalises `a`; `e = conj a b / (|a| |b|)` is the relative phase
  set c : ℂ := conj a / (‖a‖ : ℂ) with hc
  set e : ℂ := (conj a * b) / ((‖a‖ : ℂ) * (‖b‖ : ℂ)) with he
  have ha0 : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
  have hb0 : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hb
  have hca : c * a = (‖a‖ : ℂ) := by
    rw [hc, div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff ha0]
    ring
  have hcb : c * b = (‖b‖ : ℂ) * e := by
    rw [hc, he]
    field_simp
  have hcn : ‖c‖ = 1 := by
    rw [hc, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr ha)]
  have hen : ‖e‖ = 1 := by
    rw [he, norm_div, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_norm, abs_norm,
      div_self (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb))]
  have hvec : c • (a • x + b • y) = ((‖a‖ : ℝ) : ℂ) • x + ((‖b‖ : ℝ) : ℂ) • (e • y) := by
    rw [smul_add, smul_smul, smul_smul, hca, hcb, ← smul_smul]
  have hmer := hreg x (e • y) (orthonormal_pair_smul hxy hen) ‖a‖ ‖b‖ hab
  rw [← OP.frame_smul hcn, hvec, hmer, OP.frame_smul hen, OP.crossTerm_phase hreg hxy hen]
  -- `|a| |b| e = conj a b`
  set q : ℂ := conj a * b with hq
  have hab' : ((‖a‖ : ℝ) : ℂ) * ((‖b‖ : ℝ) : ℂ) * e = q := by
    rw [he]; field_simp
  have hqre : q.re = ‖a‖ * ‖b‖ * e.re := by
    rw [← hab']; simp [Complex.mul_re]
  have hqim : q.im = ‖a‖ * ‖b‖ * e.im := by
    rw [← hab']; simp [Complex.mul_im]
  rw [planeCoeff]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.mul_im]
  rw [hqre, hqim]
  ring
end Gleason.ProjectionPackage
