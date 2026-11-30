-- Prove2me | Theorems.hex_2f.hex_16.Thm_PositivityTheory_HtPt_Twpair_extZero_mem
-- name    : PositivityTheory.HtPt.Twpair.extZero_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:49:25.585054+00:00
-- url     : https://prove2.me/theorems/2f162d2b-fd03-5319-9a0b-c039ff100952
-- title:
--   Twpair: ext Zero mem
-- statement:
--   The Twpair construction uses the ext Zero mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpairAlg.lean#L66-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpairAlg.lean#L66-L88

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]

theorem PositivityTheory.HtPt.Twpair.extZero_mem {H : Subgroup T} {A : Subalgebra R (H → R)} (hA : IsHopfOrder A) (t : T) {a : H → R}
    (ha : a ∈ A) : extZero H t a ∈ indOrder H.subtype A := by sorry
