-- Prove2me | Theorems.hex_1b.hex_14.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_isPsh_mono
-- name    : ReciprocityTheory.AnForm.P.RegularChartScaling.isPsh_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:21.757761+00:00
-- url     : https://prove2.me/theorems/1b14bdd6-e35d-4cf6-90b9-0592fe935863
-- title:
--   Regular Chart Scaling: is Psh mono
-- statement:
--   The Regular Chart Scaling construction uses the is Psh mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartA.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartA.lean#L14-L16

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}

theorem ReciprocityTheory.AnForm.P.RegularChartScaling.isPsh_mono {U V : Set (Fin D → ℂ)} {φ : (Fin D → ℂ) → ℝ} (h : IsPsh U φ) (hVU : V ⊆ U) :
    IsPsh V φ := by sorry
