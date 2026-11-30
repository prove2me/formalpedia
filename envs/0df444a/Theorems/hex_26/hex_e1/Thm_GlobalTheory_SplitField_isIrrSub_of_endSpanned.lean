-- Prove2me | Theorems.hex_26.hex_e1.Thm_GlobalTheory_SplitField_isIrrSub_of_endSpanned
-- name    : GlobalTheory.SplitField.isIrrSub_of_endSpanned
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:57:44.969777+00:00
-- url     : https://prove2.me/theorems/26e117a5-6964-5784-8019-e3a7444b36de
-- title:
--   Split Field: is Irr Sub of end Spanned
-- statement:
--   The Split Field construction uses the is Irr Sub of end Spanned property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapMulVecMemOfMemSpan.lean#L68-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapMulVecMemOfMemSpan.lean#L68-L85

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.SplitField

theorem GlobalTheory.SplitField.isIrrSub_of_endSpanned {Γ L : Type} [Group Γ] [Field L] {a : ℕ} (τ : Γ →* GL (Fin a) L) (W : Submodule L (Fin a → L)) (hne : W ≠ ⊥) (hinv : IsInv τ W) (hE : EndSpanned τ W) : IsIrrSub τ W := by sorry
