-- Prove2me | Theorems.hex_2b.hex_1d.Thm_ReciprocityTheory_AnForm_P_contDiffOn_llTChart
-- name    : ReciprocityTheory.AnForm.P.contDiffOn_llTChart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:56:43.608026+00:00
-- url     : https://prove2.me/theorems/2b1d4de3-b3c5-4033-8874-bcebf1182536
-- title:
--   P: cont Diff On ll TChart
-- statement:
--   The P construction uses the cont Diff On ll TChart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L84-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L84-L92

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section

theorem ReciprocityTheory.AnForm.P.contDiffOn_llTChart (t : ℝ) (ht : 0 < t) (ht0 : t ≤ T0) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun w => ReciprocityTheory.AnForm.A.regMax (epsT 1 t)
      ![-Real.log (Real.exp 1 + 2 * fsGk j (fsQ w)), -Real.log (Real.log (1 / t))])
      {w : Fin 1 → ℂ | j = 1 → w 0 ≠ 0} := by sorry
