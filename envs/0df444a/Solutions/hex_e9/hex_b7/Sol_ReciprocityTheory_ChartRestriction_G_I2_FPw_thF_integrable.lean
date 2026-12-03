-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.FPw.thF_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:29:51.960394+00:00
-- url     : https://prove2.me/submissions/59add623-e732-4c1d-8869-d4b4ad8ced7c

import Definitions.hex_a3.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_DetMEq
import Definitions.hex_ec.hex_d1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaThContinuous
import Theorems.hex_93.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paTh_continuous
import Theorems.hex_4c.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_lat_countable
import Theorems.hex_19.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_lat_summable
import Theorems.hex_c0.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paU_int
import Theorems.hex_1d.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paU_pt
import Theorems.hex_72.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_I2_paPoly_continuous
import Theorems.hex_ee.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_I2_paW_continuous
import Theorems.hex_4f.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_I2_paW_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.FPw
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2.FPw
theorem _root_.solution (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) (Y : GT ι) {q c : ℕ} {R0 : ℝ}
    (hq : 1 ≤ q) (hR0 : 0 < R0)
    (hlat : ∀ γ ∈ lat Y.b, γ ≠ 0 → R0 ≤ Real.sqrt (q * Real.pi) * ‖γ‖)
    (hR : 16 * (2 * (Fintype.card ι : ℝ) + 1) ≤ R0 ^ 2)
    {F : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c) : Integrable (thF Y q F) ∧ Continuous (thF Y q F) := by
  have := lat_countable (ι := ι) Y.b
  obtain ⟨C, hC0, hU⟩ := paU_int hq hF hF
  obtain ⟨C', hC'0, hb⟩ := paU_pt (q := q) hF
  have hL := lat_summable (c := c) hP hA Y hq hR0 hlat hR
  have hcont : Continuous (thF Y q F) := by
    have := paTh_continuous hP hA Y hq hR0 hlat hR hF
    have := paPoly_continuous hF
    have := paW_continuous (ι := ι) q
    unfold thF; fun_prop
  refine ⟨⟨hcont.aestronglyMeasurable, ?_⟩, hcont⟩
  set g : lat Y.b → EuclideanSpace ℂ ι → ℝ := fun γ v => ‖paU q γ F v‖ * ‖F v‖ * paW q v with hg
  have hg0 : ∀ γ v, 0 ≤ g γ v := fun γ v => by have := (paW_pos q v).le; simp only [hg]; positivity
  have hpt : ∀ v, Summable (fun γ : lat Y.b => ‖paU q γ F v‖) := fun v =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => hb γ v)
      (hL.mul_left (C' * (1 + ‖v‖) ^ c * Real.exp ((q * Real.pi) * ‖v‖ ^ 2)))
  have hgs : ∀ v, Summable (fun γ => g γ v) := fun v => by
    simpa only [hg, mul_assoc] using (hpt v).mul_right (‖F v‖ * paW q v)
  have hfle : ∀ v, ‖thF Y q F v‖ ≤ ∑' γ, g γ v := by
    intro v
    have hth : ‖paTh Y q F v‖ ≤ ∑' γ : lat Y.b, ‖paU q γ F v‖ := by
      unfold paTh
      refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
      · refine (hpt v).congr fun γ => ?_
        rw [norm_mul, Y.ka_abs γ γ.2, one_mul]
      · exact tsum_congr fun γ => by rw [norm_mul, Y.ka_abs γ γ.2, one_mul]
    simp only [hg]
    rw [tsum_mul_right, tsum_mul_right, thF, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (paW_pos q v).le]
    have := (paW_pos q v).le
    gcongr
  have hsI : Summable (fun γ : lat Y.b => ∫ v, g γ v) :=
    Summable.of_nonneg_of_le (fun γ => integral_nonneg (hg0 γ)) (fun γ => (hU γ).2) (hL.mul_left C)
  show ∫⁻ v, ‖thF Y q F v‖ₑ < ⊤
  calc ∫⁻ v, ‖thF Y q F v‖ₑ ≤ ∫⁻ v, ∑' γ, ENNReal.ofReal (g γ v) := by
        refine lintegral_mono fun v => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_tsum_of_nonneg (fun γ => hg0 γ v) (hgs v)]
        exact ENNReal.ofReal_le_ofReal (hfle v)
    _ = ∑' γ, ∫⁻ v, ENNReal.ofReal (g γ v) :=
        lintegral_tsum (fun γ => (hU γ).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    _ = ∑' γ, ENNReal.ofReal (∫ v, g γ v) := by
        congr 1; funext γ
        rw [ofReal_integral_eq_lintegral_ofReal (hU γ).1 (Filter.Eventually.of_forall (hg0 γ))]
    _ = ENNReal.ofReal (∑' γ, ∫ v, g γ v) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun γ => integral_nonneg (hg0 γ)) hsI).symm
    _ < ⊤ := ENNReal.ofReal_lt_top
end ReciprocityTheory.ChartRestriction.G.I2.FPw
