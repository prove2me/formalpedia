-- Prove2me | Theorems.hex_20.hex_7e.Thm_GlobalTheory_Mem_Num_Chosen_top_ex
-- name    : GlobalTheory.Mem.Num.Chosen.top_ex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:50:58.362331+00:00
-- url     : https://prove2.me/theorems/207e8d30-2707-521b-852f-328bc82882ef
-- title:
--   Chosen: top ex
-- statement:
--   The Chosen construction uses the top ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EventuallyThickCardLeCyclicOrder.lean#L309-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EventuallyThickCardLeCyclicOrder.lean#L309-L313

import Mathlib
import Definitions.hex_6b.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EvenCeil
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Num
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits NumberField
open GlobalTheory.Mem.Num.Chosen

theorem GlobalTheory.Mem.Num.Chosen.top_ex {R : Ranks} (H : Host R) {g : R.GG} (hg : g ∈ H.topPlaces) : ∃ t ∈ H.TT, g = R.tau1 t := by sorry
