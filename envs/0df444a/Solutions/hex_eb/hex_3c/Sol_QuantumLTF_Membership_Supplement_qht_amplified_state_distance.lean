-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_amplified_state_distance
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T10:41:06.138355+00:00
-- url     : https://prove2.me/submissions/1a727d2b-0d8f-46a5-bca8-e82bc9b85196

import Mathlib
open scoped InnerProductSpace
set_option autoImplicit false

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v w a : E) (hv : ‖v‖ = 1) (ha : ‖a‖ = 1)
    {b ε μ : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (hε' : ε < b)
    (hμ : 0 ≤ μ) (hw : ‖w-(b:ℂ) • v‖ ≤ ε)
    (hoverlap : 1-μ ≤ (⟪a, ((‖w‖:ℂ)⁻¹) • w⟫_ℂ).re) :
    ‖a-v‖ ≤ Real.sqrt (2*μ) + 2*ε/b := by
  let s := ‖w‖
  let u := ((s:ℂ)⁻¹) • w
  have hnorm : ‖(b:ℂ) • v‖ = b := by rw [norm_smul, hv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,mul_one]
  have hsb : |s-b| ≤ ε := by
    have H := abs_norm_sub_norm_le w ((b:ℂ) • v)
    rw [hnorm] at H
    exact H.trans hw
  have hs : 0 < s := by linarith [(abs_le.mp hsb).1]
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact inv_mul_cancel₀ hs.ne'
  have hu' : ‖a-u‖ ≤ Real.sqrt (2*μ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [norm_sub_sq (𝕜 := ℂ), ha, hu, Real.sq_sqrt (by positivity)]
    change 1^2-2*(⟪a,u⟫_ℂ).re+1^2 ≤ _
    exact (by linarith : 1^2-2*(⟪a,u⟫_ℂ).re+1^2 ≤ 2*μ)
  have he : u-v = ((b:ℂ)⁻¹) • (((b-s:ℝ):ℂ) • u + (w-(b:ℂ) • v)) := by
    have H : (s:ℂ) • u = w := by
      change (s:ℂ) • (((s:ℂ)⁻¹) • w) = w
      rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'),one_smul]
    apply (smul_right_injective E (Complex.ofReal_ne_zero.mpr hb.ne'))
    change (b:ℂ) • (u-v) = (b:ℂ) • (((b:ℂ)⁻¹) • _)
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne'),one_smul,
      Complex.ofReal_sub,sub_smul, H,smul_sub]
    abel
  have huv : ‖u-v‖ ≤ 2*ε/b := by
    rw [he,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.le)
    apply (norm_add_le _ _).trans
    rw [norm_smul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    linarith
  calc
    ‖a-v‖ = ‖(a-u)+(u-v)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖a-u‖+‖u-v‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hu' huv
