-- Prove2me | Theorems.hex_2c.hex_f3.Thm_PositivityTheory_HtPt_Plen_ord_eq
-- name    : PositivityTheory.HtPt.Plen.ord_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:37.370678+00:00
-- url     : https://prove2.me/theorems/2cf335ba-a51a-435e-b779-71c4eb76cf47
-- title:
--   Plen: ord eq
-- statement:
--   The Plen construction uses the ord eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsMaximalOfNeBot.lean#L132-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsMaximalOfNeBot.lean#L132-L143

import Definitions.hex_b1.hex_ed.Def_GroundTheory_FunctionField_PlaceBridge
import Definitions.hex_ea.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PNoetherIntegralClosure
import Definitions.hex_28.hex_f2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsMaximalOfNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Plen
open GroundTheory.FunctionField IsLocalRing
variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]

theorem PositivityTheory.HtPt.Plen.ord_eq (v : Place k K) (x : v.ring) (hx : x ≠ 0) :
    ∃ n : ℕ, Ring.ord v.ring x = n ∧ v.ord (x : K) = n := by sorry
