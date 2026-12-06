-- Prove2me | Theorems.hex_09.hex_cb.Thm_GlobalTheory_LogGrowth_logShift_lse
-- name    : GlobalTheory.LogGrowth.logShift_lse
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:46:38.214615+00:00
-- url     : https://prove2.me/theorems/09cb94b1-c7be-56db-af28-d6fb25145be4
-- title:
--   Log Growth: log Shift lse
-- statement:
--   The Log Growth construction uses the log Shift lse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedExtensionEtaleSteinLogGrowthWeight.lean#L45-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedExtensionEtaleSteinLogGrowthWeight.lean#L45-L78

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_31.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffHoloSmoothDbarFormulaStatement
import Definitions.hex_4c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedExtensionEtaleSteinSqIntegrableStatement
import Definitions.hex_e5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoloLimitIncreasingWeightsStatement
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedExtensionEtaleSteinLogGrowthWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.LogGrowth
noncomputable section

theorem GlobalTheory.LogGrowth.logShift_lse {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (X : EtaleStein n M) (k : ℕ) :
    SmoothR n X.z (fun x => Real.log (1 + Real.exp (X.e x) / ((k : ℝ) + 1))) ∧
      LeviNonneg n X.z (fun x => Real.log (1 + Real.exp (X.e x) / ((k : ℝ) + 1))) := by sorry
