-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Sh.omC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:07:16.156375+00:00
-- url     : https://prove2.me/submissions/2e8e27de-3f36-42ed-b884-f5be2441e454

import Mathlib
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_05.hex_51.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_OmBStatement
import Theorems.hex_ae.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PowerSeriesCoeffGaps_exists_real
import Theorems.hex_1e.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PowerSeriesCoeffGaps_v_zeta_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Sh
open ReciprocityTheory.PGsh
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Sh
theorem _root_.solution : OmCStatement := by
  intro C _ _ _ v p hp hp1 lg Ω x₁ ζ hl0 hl1 hΩ _ hx hζ hN
  have h2 := hN 2 (by norm_num)
  have hc0 : PowerSeries.coeff 0 (expComp Ω lg) = 1 := by
    simp [expComp, PowerSeries.coeff_mk]
  have hc1 : PowerSeries.coeff 1 (expComp Ω lg) = Ω := by
    rw [expComp, PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hl1]
  rw [Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1, pow_zero, pow_one, mul_one] at h2
  have hz := PowerSeriesCoeffGaps.v_zeta_sub_one v hp hp1 hζ
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlt : ((1 / ((p : ℝ) - 1) : ℝ) : WithTop ℝ) < v (ζ - (1 + Ω * x₁)) := by
    refine lt_of_lt_of_le ?_ h2
    have h12 : 1 / ((p : ℝ) - 1) < ((2 : ℕ) : ℝ) / ((p : ℝ) - 1) := by
      rw [div_lt_div_iff_of_pos_right (by linarith)]; norm_num
    exact WithTop.coe_lt_coe.mpr h12
  have e : Ω * x₁ = (ζ - 1) + -(ζ - (1 + Ω * x₁)) := by ring
  have hd : v (ζ - 1) ≠ v (-(ζ - (1 + Ω * x₁))) := by rw [v.map_neg, hz]; exact hlt.ne
  have hv : v (Ω * x₁) = ((1 / ((p : ℝ) - 1) : ℝ) : WithTop ℝ) := by
    rw [e, v.map_add_of_distinct_val hd, hz, v.map_neg, min_eq_left hlt.le]
  obtain ⟨r, hr⟩ := PowerSeriesCoeffGaps.exists_real v hΩ
  rw [v.map_mul, hr, hx, ← WithTop.coe_add] at hv
  have h3 := WithTop.coe_injective hv
  have h4 : r = 0 := by linarith
  rw [hr, h4, WithTop.coe_zero]
end ReciprocityTheory.ChartRestriction.G.Sh
