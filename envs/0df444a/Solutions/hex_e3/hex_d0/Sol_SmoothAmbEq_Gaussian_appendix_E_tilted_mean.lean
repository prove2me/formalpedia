-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.appendix_E_tilted_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:01:13.363196+00:00
-- url     : https://prove2.me/submissions/1979f21d-195b-4463-a1bc-f69944fe923e

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate
import Theorems.hex_ce.hex_45.Thm_SmoothAmbEq_Gaussian_lemma_C_2

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open SmoothAmbEq.Gaussian

namespace Tilt

lemma zeta_pos (M : Model) {t : ℝ} (ht : 0 ≤ t) : 0 < M.ζ t := by
  have h1 := M.hσ; have h2 := M.hσ₀
  unfold Model.ζ; positivity

theorem tilted_mean (M : Model) (c : Coeffs) (t β : ℝ) (ht : 0 ≤ t)
    (hpos : 0 < (M.ζ t)⁻¹ - M.α * c.m₃ t) :
    (∫ z, z * Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal))
        / (∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal))
      = ((M.ζ t)⁻¹ * β + M.α * c.m₂ t * β + M.α * c.m₅ t) / ((M.ζ t)⁻¹ - M.α * c.m₃ t) ∧
    (∫ z, z * Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal))
        / (∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal)) - β
      = ((M.α * c.m₂ t + M.α * c.m₃ t) * β + M.α * c.m₅ t) / ((M.ζ t)⁻¹ - M.α * c.m₃ t) := by
  have hζ := zeta_pos M ht
  set ζ := M.ζ t with hζdef
  set v : ℝ≥0 := ζ.toNNReal with hv
  have hvr : (v : ℝ) = ζ := Real.coe_toNNReal _ hζ.le
  set a := 1 / 2 * (M.α * c.m₃ t) with ha
  set b := M.α * (c.m₂ t * β + c.m₅ t) with hb
  set K := M.α * (1 / 2 * c.m₁ t * β ^ 2 + c.m₄ t * β + c.m₆ t) with hK
  have hsplit : ∀ z, Real.exp (M.α * fz c z t β) = Real.exp K * Real.exp (a * z ^ 2 + b * z) := by
    intro z; rw [← Real.exp_add]; congr 1; simp only [fz, ha, hb, hK]; ring
  have h2av : 2 * a * (v : ℝ) < 1 := by
    rw [hvr, ha]
    have : ζ * ((ζ)⁻¹ - M.α * c.m₃ t) > 0 := mul_pos hζ hpos
    have e : ζ * ((ζ)⁻¹ - M.α * c.m₃ t) = 1 - M.α * c.m₃ t * ζ := by field_simp
    nlinarith
  obtain ⟨hL, hI, hN⟩ := (lemma_C_2 β a b v).1 h2av
  set q := 1 - 2 * a * (v : ℝ) with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  set Ex := Real.exp ((2 * a * β ^ 2 + 2 * β * b + b ^ 2 * v) / (2 * (1 - 2 * a * v))) with hEx
  -- denominator
  have hD : ∫ z, Real.exp (a * z ^ 2 + b * z) ∂(gaussianReal β v) = 1 / Real.sqrt q * Ex := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
      (by fun_prop), hL, ENNReal.toReal_ofReal (by positivity)]
  have hNum : ∫ z, z * Real.exp (M.α * fz c z t β) ∂(gaussianReal β v)
      = Real.exp K * ((β + b * v) / q ^ ((3 : ℝ) / 2) * Ex) := by
    simp_rw [hsplit]
    rw [← hN, ← integral_const_mul]; congr 1; funext z; ring
  have hDen : ∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β v)
      = Real.exp K * (1 / Real.sqrt q * Ex) := by
    simp_rw [hsplit]; rw [integral_const_mul, hD]
  have hq32 : q ^ ((3 : ℝ) / 2) = q * Real.sqrt q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq0.le (by norm_num)]; norm_num
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hEx0 : 0 < Ex := Real.exp_pos _
  have hratio : (∫ z, z * Real.exp (M.α * fz c z t β) ∂(gaussianReal β v))
      / (∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β v)) = (β + b * ζ) / q := by
    rw [hNum, hDen, hq32, ← hvr]
    have := Real.exp_pos K
    field_simp
  have hqζ : q = ζ * (ζ⁻¹ - M.α * c.m₃ t) := by
    rw [hq, hvr, ha]; field_simp
  have hfin : (β + b * ζ) / q = (ζ⁻¹ * β + M.α * c.m₂ t * β + M.α * c.m₅ t) / (ζ⁻¹ - M.α * c.m₃ t) := by
    rw [hqζ, hb]
    field_simp
    ring
  refine ⟨by rw [hratio, hfin], ?_⟩
  rw [hratio, hfin, eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne']
  ring

end Tilt

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (c : Coeffs) (t β : ℝ) (ht : 0 ≤ t)
    (hpos : 0 < (M.ζ t)⁻¹ - M.α * c.m₃ t) :
    (∫ z, z * Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal))
        / (∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal))
      = ((M.ζ t)⁻¹ * β + M.α * c.m₂ t * β + M.α * c.m₅ t) / ((M.ζ t)⁻¹ - M.α * c.m₃ t) ∧
    (∫ z, z * Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal))
        / (∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal)) - β
      = ((M.α * c.m₂ t + M.α * c.m₃ t) * β + M.α * c.m₅ t) / ((M.ζ t)⁻¹ - M.α * c.m₃ t) :=
  Tilt.tilted_mean M c t β ht hpos
