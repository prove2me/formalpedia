-- Prove2me | Theorems.hex_3b.hex_91.Thm_GlobalTheory_SkodaIter_good_sum
-- name    : GlobalTheory.SkodaIter.good_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:58:36.512703+00:00
-- url     : https://prove2.me/theorems/3b91ab12-2e1f-57b8-b426-8401dcaf14bd
-- title:
--   Skoda Iter: good sum
-- statement:
--   The Skoda Iter construction uses the good sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/IntegrandAemeasurable.lean#L74-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/IntegrandAemeasurable.lean#L74-L98

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_e8.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfD
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_7f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IntegrandAemeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.SkodaIter
noncomputable section
variable {n : ℕ} {U : Set (V n)}

theorem GlobalTheory.SkodaIter.good_sum (hU : IsOpen U) {s : Fin n → V n → ℂ}
    (hs : ∀ k, DifferentiableOn ℂ (s k) U) {ph : V n → ℝ} (hph : ContinuousOn ph U) (t : ℝ)
    {ι : Type*} (G : ι → V n → ℂ) (T : Finset ι)
    (hG : ∀ i, DifferentiableOn ℂ (G i) U ∧ ∫⁻ z in U, integrand s ph t (G i) z < ⊤) :
    DifferentiableOn ℂ (fun y => ∑ i ∈ T, G i y) U ∧
      ∫⁻ z in U, integrand s ph t (fun y => ∑ i ∈ T, G i y) z < ⊤ := by sorry
