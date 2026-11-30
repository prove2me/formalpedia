-- Prove2me | Theorems.hex_05.hex_6b.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_exists_re_of_levi_zero
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.exists_re_of_levi_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:43:12.571826+00:00
-- url     : https://prove2.me/theorems/056b2244-bfcc-43ba-adb4-dc342da46fee
-- title:
--   Holomorphic Minor Charts: exists re of levi zero
-- statement:
--   The Holomorphic Minor Charts construction uses the exists re of levi zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/CPluri.lean#L8-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/CPluri.lean#L8-L70

import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_19.hex_9b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CPluri
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
open ReciprocityTheory.AnForm Filter Topology Set Metric Complex

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.exists_re_of_levi_zero {e : ℕ} {d : (Fin e → ℂ) → ℝ} {c : Fin e → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ContDiffOn ℝ 2 d (ball c r)) (h0 : ∀ z ∈ ball c r, ∀ w, levi d z w = 0) :
    ∃ G : (Fin e → ℂ) → ℂ, AnalyticOnNhd ℂ G (ball c r) ∧ ∀ z ∈ ball c r, d z = (G z).re := by sorry
