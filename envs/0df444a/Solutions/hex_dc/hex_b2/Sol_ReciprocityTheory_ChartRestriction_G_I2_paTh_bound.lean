-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.paTh_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:14:14.689522+00:00
-- url     : https://prove2.me/submissions/1b084dc3-4ef6-485d-bf11-539dc3a60889

import Definitions.hex_8f.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAB
import Definitions.hex_de.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_RCauchy
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Theorems.hex_2f.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_I2_paSum_all
import Theorems.hex_bd.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_Hf_eq_inner
import Theorems.hex_bf.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_I2_Hf_eq_inner
import Theorems.hex_20.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_I2_paPoly_growth
import Theorems.hex_33.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_pow_gauss_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex Metric
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) (Y : GT ι) {q c : ℕ} {R0 : ℝ}
    (hq : 1 ≤ q) (hR0 : 0 < R0)
    (hlat : ∀ γ ∈ lat Y.b, γ ≠ 0 → R0 ≤ Real.sqrt (q * Real.pi) * ‖γ‖)
    (hR : 16 * (2 * (Fintype.card ι : ℝ) + 1) ≤ R0 ^ 2)
    {F : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c) (R : ℝ) :
    ∃ u : lat Y.b → ℝ, Summable u ∧
      ∀ γ : lat Y.b, ∀ v : EuclideanSpace ℂ ι, ‖v‖ ≤ R → ‖Y.ka γ * paU q γ F v‖ ≤ u γ := by
  obtain ⟨C, hC0, hC⟩ := paPoly_growth hF
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set b : ℝ := q * Real.pi with hb
  have hb0 : 0 < b := by positivity
  set R' := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  set K : ℝ := 2 ^ c * (2 + c.factorial * (2 / (5 / 16 * b)) ^ c) with hK
  have hK0 : 0 ≤ K := by positivity
  set M : ℝ := C * Real.exp (2 * b * R' ^ 2) * (1 + R') ^ c * K with hM
  refine ⟨fun γ => M * Real.exp (-b * ‖(γ : EuclideanSpace ℂ ι)‖ ^ 2 / 16),
    (paSum_all hP hA Y hq hR0 hlat hR).mul_left M, fun γ v hv => ?_⟩
  rw [norm_mul, Y.ka_abs γ γ.2, one_mul]
  have hv' : ‖v‖ ≤ R' := hv.trans (le_max_left _ _)
  set g0 : EuclideanSpace ℂ ι := (γ : EuclideanSpace ℂ ι) with hg0
  set t := ‖g0‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hexp : ‖cexp (q * Real.pi * Hf v g0 - q * Real.pi * Hf g0 g0 / 2)‖ ≤
      Real.exp (b * R' * t - b * t ^ 2 / 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have h1 : (Hf v g0).re ≤ R' * t := by
      calc (Hf v g0).re ≤ ‖Hf v g0‖ := Complex.re_le_norm _
        _ = ‖inner ℂ g0 v‖ := by rw [Hf_eq_inner]
        _ ≤ t * ‖v‖ := norm_inner_le_norm _ _
        _ ≤ t * R' := mul_le_mul_of_nonneg_left hv' ht0
        _ = R' * t := mul_comm _ _
    have h2 : (Hf g0 g0).re = t ^ 2 := by
      rw [Hf_eq_inner, inner_self_eq_norm_sq_to_K]; norm_cast
    have e : ((q : ℂ) * Real.pi * Hf v g0 - q * Real.pi * Hf g0 g0 / 2).re =
        b * (Hf v g0).re - b * (Hf g0 g0).re / 2 := by
      simp [hb, Complex.mul_re]
    rw [e, h2]
    nlinarith
  have hFb : ‖F (v - g0)‖ ≤ C * ((1 + R') ^ c * (1 + t) ^ c) := by
    refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ c
    have := norm_sub_le v g0
    nlinarith
  have hG := pa_pow_gauss_le c (b := 5 / 16 * b) (by positivity) ht0
  have hG' : (1 + t) ^ c * Real.exp (-(5 / 16 * b) * t ^ 2) ≤ K := by
    refine hG.trans ?_
    rw [← hK]
    exact mul_le_of_le_one_right hK0 (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
  have hsplit : Real.exp (b * R' * t - b * t ^ 2 / 2) ≤ Real.exp (2 * b * R' ^ 2) *
      (Real.exp (-(5 / 16 * b) * t ^ 2) * Real.exp (-b * t ^ 2 / 16)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hb0.le (sq_nonneg (R' - t / 4))]
  unfold paU
  rw [norm_mul]
  calc ‖cexp (q * Real.pi * Hf v g0 - q * Real.pi * Hf g0 g0 / 2)‖ * ‖F (v - g0)‖
      ≤ Real.exp (b * R' * t - b * t ^ 2 / 2) * (C * ((1 + R') ^ c * (1 + t) ^ c)) :=
        mul_le_mul hexp hFb (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (2 * b * R' ^ 2) * (Real.exp (-(5 / 16 * b) * t ^ 2) * Real.exp (-b * t ^ 2 / 16)) *
        (C * ((1 + R') ^ c * (1 + t) ^ c)) :=
        mul_le_mul_of_nonneg_right hsplit (by positivity)
    _ = C * Real.exp (2 * b * R' ^ 2) * (1 + R') ^ c *
        ((1 + t) ^ c * Real.exp (-(5 / 16 * b) * t ^ 2)) * Real.exp (-b * t ^ 2 / 16) := by ring
    _ ≤ C * Real.exp (2 * b * R' ^ 2) * (1 + R') ^ c * K * Real.exp (-b * t ^ 2 / 16) := by
        gcongr
    _ = M * Real.exp (-b * t ^ 2 / 16) := by rw [hM]
end ReciprocityTheory.ChartRestriction.G.I2
