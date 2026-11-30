-- Prove2me | Theorems.hex_00.hex_60.Thm_GlobalTheory_LeastExponentProbe_phiC_eq_zero_of_neg
-- name    : GlobalTheory.LeastExponentProbe.phiC_eq_zero_of_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:36:36.076595+00:00
-- url     : https://prove2.me/theorems/00608e6e-6db2-52f5-80a9-fe0171db9765
-- title:
--   Least Exponent Probe: phi C eq zero of neg
-- statement:
--   The Least Exponent Probe construction uses the phi C eq zero of neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/PhiCOfNoIntegralForm.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/PhiCOfNoIntegralForm.lean#L42-L53

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FunctionalValuesNonempty
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PhiCOfNoIntegralForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ModuliIntegralCharts
open GlobalTheory.LeastExponentCompare
open scoped Pointwise
open GlobalTheory GlobalTheory.LeastExponentProbe
variable {E : Type} [Field E] [NumberField E] {cj : E → E}
variable {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]

theorem GlobalTheory.LeastExponentProbe.phiC_eq_zero_of_neg (b : SymB cj Y) {x : ℝ} (hx : x ∈ vals b) (hneg : x < 0) : phiC cj b = 0 := by sorry
