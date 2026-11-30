-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Compare.le_log_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:41:55.617596+00:00
-- url     : https://prove2.me/submissions/4d07a5db-320d-4546-b4b4-0e73d4d9589e

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_75.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GluedLocalRegularizationsOnAtlas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.Compare
open ReciprocityTheory.AnForm.P.RegularChartScaling
namespace GlobalTheory.CompanionTheory.Ar.Giv.Compare
theorem _root_.solution {t : ℝ} (ht : 0 < t) (hℓ : Real.exp 1 ≤ Real.log (1 / t)) :
    t ≤ Real.log (Real.log (1 / t)) / Real.log (1 / t) := by
  set ℓ := Real.log (1 / t) with hdef
  have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hℓ1 : 1 ≤ ℓ := he.trans hℓ
  have hlog : 1 ≤ Real.log ℓ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hℓ
  have hexp : Real.exp ℓ = 1 / t := Real.exp_log (by positivity)
  have h1 : ℓ + 1 ≤ 1 / t := by rw [← hexp]; exact Real.add_one_le_exp ℓ
  rw [le_div_iff₀ (by linarith)]
  have h2 : ℓ * t ≤ 1 := by
    have : (ℓ + 1) * t ≤ (1 / t) * t := mul_le_mul_of_nonneg_right h1 ht.le
    rw [one_div, inv_mul_cancel₀ ht.ne'] at this
    nlinarith
  linarith
end GlobalTheory.CompanionTheory.Ar.Giv.Compare
