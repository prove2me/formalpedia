-- Prove2me | Theorems.hex_1e.hex_7f.Thm_GlobalTheory_Forms_exists_balForms_lift
-- name    : GlobalTheory.Forms.exists_balForms_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:14:04.360049+00:00
-- url     : https://prove2.me/theorems/1e7f9bc8-e3fc-59e2-b6a1-4a3a3408f085
-- title:
--   Forms: exists bal Forms lift
-- statement:
--   The Forms construction uses the exists bal Forms lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L102-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L102-L117

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {O : Type*} [CommRing O] [StarRing O] {X : Type*} [AddCommGroup X] [Module O X]

theorem GlobalTheory.Forms.exists_balForms_lift {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] [Module.Free ℤ O] {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (p : A →+ B) (hp : Function.Surjective p) {τ : Bil X B}
    (hτ : τ ∈ balForms ℤ O X B) :
    ∃ T ∈ balForms ℤ O X A, ∀ y x, p (T y x) = τ y x := by sorry
