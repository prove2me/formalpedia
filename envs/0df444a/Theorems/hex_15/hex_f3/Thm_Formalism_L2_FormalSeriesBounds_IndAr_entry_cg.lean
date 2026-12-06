-- Prove2me | Theorems.hex_15.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_IndAr_entry_cg
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.entry_cg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:49:36.016212+00:00
-- url     : https://prove2.me/theorems/15f39929-68d1-53dc-a9da-d61204f303f2
-- title:
--   Ind Ar: entry cg
-- statement:
--   The Ind Ar construction uses the entry cg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L406-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L406-L501

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]

theorem Formalism.L2.FormalSeriesBounds.IndAr.entry_cg (em : ZMod d → O →+* C) (hint : ∀ a x, V.Ge 0 (em a x)) (xs : ZMod d × ZMod d → O) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfrob : ∀ t b, V.Ge δ (em (b + 1) (xs t) - em b (xs t) ^ V.l))
    (hsep : ∀ t : ZMod d × ZMod d, t.1 ≠ t.2 → V.v (em t.1 (xs t) - em t.2 (xs t)) = 0)
    (a b : ZMod d) (s : ℕ) :
    V.Ge 0 (∏ t ∈ TT d, fac V em xs a b s t) ∧
      Cg V δ (∏ t ∈ TT d, fac V em xs a b s t) (if b = a + (s : ZMod d) then 1 else 0) := by sorry
