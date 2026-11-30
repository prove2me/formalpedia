-- Prove2me | Theorems.hex_13.hex_0c.Thm_PositivityTheory_HtPt_Gi_pow_pull
-- name    : PositivityTheory.HtPt.Gi.pow_pull
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:48:32.51413+00:00
-- url     : https://prove2.me/theorems/130c486c-8f10-4831-a859-9922cca8313d
-- title:
--   Gi: pow pull
-- statement:
--   The Gi construction uses the pow pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GiResAlg.lean#L12-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GiResAlg.lean#L12-L45

import Definitions.hex_0a.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivHopf
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_15.hex_42.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gi
variable {R : Type} [CommRing R] {T T' : Type} [CommGroup T] [CommGroup T']

theorem PositivityTheory.HtPt.Gi.pow_pull [Finite T] {B : Subalgebra R (T → R)} (hB : IsHopfOrder B) {f : T → R} (hf : f ∈ B) (k : ℕ) :
    (fun t => f (t ^ k)) ∈ B := by sorry
