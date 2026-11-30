-- Prove2me | Theorems.hex_03.hex_6f.Thm_PositivityTheory_HtPt_Plen_resHom_eq_zero
-- name    : PositivityTheory.HtPt.Plen.resHom_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:48:51.578782+00:00
-- url     : https://prove2.me/theorems/036fa847-9cd4-51ca-983e-a2c3889660ba
-- title:
--   Plen: res Hom eq zero
-- statement:
--   The Plen construction uses the res Hom eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsMaximalOfNeBot.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsMaximalOfNeBot.lean#L76-L80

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
omit [IsFunctionField k K]

theorem PositivityTheory.HtPt.Plen.resHom_eq_zero (A : Type) [CommRing A] [Algebra k A] [Algebra A K] [IsScalarTower k A K]
    (v : Place k K) (hv : ∀ a : A, algebraMap A K a ∈ v.ring) (a : A) :
    resHom A v hv a = 0 ↔ v.ring.valuation (algebraMap A K a) < 1 := by sorry
