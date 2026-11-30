-- Prove2me | Theorems.hex_0e.hex_41.Thm_GlobalTheory_SplitField_endSpanned_of_endSpanned_map
-- name    : GlobalTheory.SplitField.endSpanned_of_endSpanned_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:04:11.267268+00:00
-- url     : https://prove2.me/theorems/0e41c745-9498-431f-ab02-ad17f1de037e
-- title:
--   Split Field: end Spanned of end Spanned map
-- statement:
--   The Split Field construction uses the end Spanned of end Spanned map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EndSpannedByRepMatricesOfScalarExtension.lean#L7-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EndSpannedByRepMatricesOfScalarExtension.lean#L7-L97

import Mathlib
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
import Definitions.hex_58.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EndSpannedByRepMatricesOfScalarExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.SplitField
open GlobalTheory GlobalTheory.SplitField

theorem GlobalTheory.SplitField.endSpanned_of_endSpanned_map {Γ L E : Type} [Group Γ] [Field L] [Field E] (f : L →+* E) {a : ℕ}
    (τ : Γ →* GL (Fin a) L) (U : Submodule L (Fin a → L))
    (h : EndSpanned (mapRep f τ) (Submodule.span E ((fun v => f ∘ v) '' (U : Set (Fin a → L))))) :
    EndSpanned τ U := by sorry
