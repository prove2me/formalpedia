-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.oc_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:08:32.155675+00:00
-- url     : https://prove2.me/submissions/d8a7cbbe-d3ac-4a9c-a28b-0a2468cfc8eb

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_a1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalPshRegularizationLogBoundStatement
import Definitions.hex_58.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalRegularizationGradientBoundStatement
import Definitions.hex_51.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MollifyConvergesC2Rate
import Definitions.hex_77.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLeviPshRegularization
import Theorems.hex_a8.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Giv_oc_ell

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
variable {D : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {t C₁ C : ℝ} (ht : 0 < t) (hte : t ≤ Real.exp (-Real.exp 1)) (hC₁ : 1 ≤ C₁)
    (hC : C₁ ≤ C) : epsT C₁ t ≤ epsT C t ∧ epsT C₁ t ≤ C₁ * Real.log (Real.log (1 / t)) := by
  obtain ⟨h1, h2⟩ := oc_ell ht hte
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hℓ : 0 < Real.log (1 / t) := by linarith
  unfold epsT
  constructor
  · apply div_le_div_of_nonneg_right _ hℓ.le
    exact mul_le_mul_of_nonneg_right hC (by linarith)
  · rw [div_le_iff₀ hℓ]
    have : 0 ≤ C₁ * Real.log (Real.log (1 / t)) := by positivity
    nlinarith
end GlobalTheory.CompanionTheory.Ar.Giv
