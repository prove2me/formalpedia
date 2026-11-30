-- Prove2me | Theorems.hex_2e.hex_e1.Thm_GlobalTheory_GenericOrder_card_le_of_span
-- name    : GlobalTheory.GenericOrder.card_le_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:18:57.742771+00:00
-- url     : https://prove2.me/theorems/2ee111f0-2601-455d-9911-5a5b86507ae8
-- title:
--   Generic Order: card le of span
-- statement:
--   The Generic Order construction uses the card le of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfSpan.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfSpan.lean#L9-L27

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.GenericOrder

theorem GlobalTheory.GenericOrder.card_le_of_span {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] (g : R) {n : ℕ}
    [Finite (R ⧸ Ideal.span {g})] (q : Fin n → Q) (hq : ∀ b, g • q b = 0)
    (hs : Submodule.span R (Set.range q) = ⊤) :
    Nat.card Q ≤ Nat.card (R ⧸ Ideal.span {g}) ^ n := by sorry
