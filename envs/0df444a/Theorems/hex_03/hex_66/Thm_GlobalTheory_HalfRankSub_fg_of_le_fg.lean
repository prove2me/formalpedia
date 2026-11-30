-- Prove2me | Theorems.hex_03.hex_66.Thm_GlobalTheory_HalfRankSub_fg_of_le_fg
-- name    : GlobalTheory.HalfRankSub.fg_of_le_fg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:30:11.386199+00:00
-- url     : https://prove2.me/theorems/0366bdb3-cca5-5748-be4c-52e8e0190ae7
-- title:
--   Half Rank Sub: fg of le fg
-- statement:
--   The Half Rank Sub construction uses the fg of le fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsHalfRankSub.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsHalfRankSub.lean#L8-L13

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHalfRankSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.HalfRankSub

theorem GlobalTheory.HalfRankSub.fg_of_le_fg {R M : Type} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    {L X : Submodule R M} (hL : L.FG) (hX : X ≤ L) : X.FG := by sorry
