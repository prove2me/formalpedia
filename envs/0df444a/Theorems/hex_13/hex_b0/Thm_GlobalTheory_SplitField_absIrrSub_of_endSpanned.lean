-- Prove2me | Theorems.hex_13.hex_b0.Thm_GlobalTheory_SplitField_absIrrSub_of_endSpanned
-- name    : GlobalTheory.SplitField.absIrrSub_of_endSpanned
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:58:45.613433+00:00
-- url     : https://prove2.me/theorems/13b0fe96-00a9-5094-975e-271974667ef2
-- title:
--   Split Field: abs Irr Sub of end Spanned
-- statement:
--   The Split Field construction uses the abs Irr Sub of end Spanned property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapMulVecMemOfMemSpan.lean#L104-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapMulVecMemOfMemSpan.lean#L104-L168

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

theorem GlobalTheory.SplitField.absIrrSub_of_endSpanned {Γ L : Type} [Group Γ] [Field L] {a : ℕ} (τ : Γ →* GL (Fin a) L) (W : Submodule L (Fin a → L)) (hne : W ≠ ⊥) (hinv : IsInv τ W) (hE : EndSpanned τ W) : AbsIrrSub τ W := by sorry
