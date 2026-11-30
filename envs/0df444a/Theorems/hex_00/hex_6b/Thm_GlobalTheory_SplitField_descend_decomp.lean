-- Prove2me | Theorems.hex_00.hex_6b.Thm_GlobalTheory_SplitField_descend_decomp
-- name    : GlobalTheory.SplitField.descend_decomp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:09:51.579976+00:00
-- url     : https://prove2.me/theorems/006b49a5-2d35-5f86-ad0f-0f26ee4420ea
-- title:
--   Split Field: descend decomp
-- statement:
--   The Split Field construction uses the descend decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsInternalStableDecompositionDescendsToSubfi.lean#L19-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsInternalStableDecompositionDescendsToSubfi.lean#L19-L66

import Mathlib
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
import Definitions.hex_0a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInternalStableDecompositionDescendsToSubfi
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

theorem GlobalTheory.SplitField.descend_decomp {Γ L E : Type} [Group Γ] [Field L] [Field E] (f : L →+* E) {a n : ℕ}
    (τ : Γ →* GL (Fin a) L) (Vs : Fin n → Submodule E (Fin a → E)) (hint : DirectSum.IsInternal Vs)
    (hinv : ∀ m, IsInv (mapRep f τ) (Vs m))
    (hspan : ∀ m, Vs m ≤ Submodule.span E ((fun v => f ∘ v) '' {v : Fin a → L | f ∘ v ∈ Vs m})) :
    ∃ Us : Fin n → Submodule L (Fin a → L), DirectSum.IsInternal Us ∧
      ∀ m, IsInv τ (Us m) ∧ Submodule.span E ((fun v => f ∘ v) '' (Us m : Set (Fin a → L))) = Vs m := by sorry
