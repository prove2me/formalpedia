-- Prove2me | Theorems.hex_22.hex_bf.Thm_ReciprocityTheory_AnForm_A_PshMean_subMeanValuePolydisc_holds
-- name    : ReciprocityTheory.AnForm.A.PshMean.subMeanValuePolydisc_holds
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:40:12.375661+00:00
-- url     : https://prove2.me/theorems/22bff0fd-9cb5-4c91-a6b1-848bf66d8d98
-- title:
--   Psh Mean: sub Mean Value Polydisc holds
-- statement:
--   The Psh Mean construction uses the sub Mean Value Polydisc holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/PshMean.lean#L42-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/PshMean.lean#L42-L156

import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_e5.hex_fd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Filter Topology Real
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PshMean
noncomputable section
variable {D : ℕ}

theorem ReciprocityTheory.AnForm.A.PshMean.subMeanValuePolydisc_holds : SubMeanPolydiscStatement := by sorry
