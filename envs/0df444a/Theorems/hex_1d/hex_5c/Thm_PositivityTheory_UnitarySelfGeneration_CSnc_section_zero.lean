-- Prove2me | Theorems.hex_1d.hex_5c.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_section_zero
-- name    : PositivityTheory.UnitarySelfGeneration.CSnc.section_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:40:43.290138+00:00
-- url     : https://prove2.me/theorems/1d5c2bd0-6899-553d-99bd-3c28cdd2cf0c
-- title:
--   CSnc: section zero
-- statement:
--   The CSnc construction uses the section zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/SmoothContinuousAt.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/SmoothContinuousAt.lean#L19-L23

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_b3.hex_a9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.CSnc
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology Set Asymptotics HolomorphicMinorCharts
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem PositivityTheory.UnitarySelfGeneration.CSnc.section_zero {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ} (hs : IsSection A L s) {x x' y : X}
    (h : y ∈ L.U x) (h' : y ∈ L.U x') (h0 : s x y = 0) : s x' y = 0 := by sorry
