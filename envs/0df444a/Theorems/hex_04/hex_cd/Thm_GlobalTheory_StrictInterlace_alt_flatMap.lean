-- Prove2me | Theorems.hex_04.hex_cd.Thm_GlobalTheory_StrictInterlace_alt_flatMap
-- name    : GlobalTheory.StrictInterlace.alt_flatMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:11:55.52055+00:00
-- url     : https://prove2.me/theorems/04cda034-21e5-566d-8979-8631438d0f69
-- title:
--   Strict Interlace: alt flat Map
-- statement:
--   The Strict Interlace construction uses the alt flat Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StrictInterlaceGanGrossPrasadBigSmall.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StrictInterlaceGanGrossPrasadBigSmall.lean#L29-L40

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_8e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StrictInterlaceGanGrossPrasadBigSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open GlobalTheory GlobalTheory.StrictInterlace

theorem GlobalTheory.StrictInterlace.alt_flatMap {ι : Type} (f g h : ι → List ℚ)
    (seg : ∀ i x L, (f i ++ L).Pairwise (· > ·) → Above x (f i ++ L) → ∃ y, Alt x (g i) (h i) y ∧ Above y L)
    (l : List ι) (L : List ℚ) : ∀ x, (l.flatMap f ++ L).Pairwise (· > ·) → Above x (l.flatMap f ++ L) →
      ∃ y, Alt x (l.flatMap g) (l.flatMap h) y ∧ Above y L := by sorry
