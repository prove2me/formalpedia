-- Prove2me | Theorems.hex_26.hex_5f.Thm_GlobalTheory_Forms_exists_linearMap_lift_of_int
-- name    : GlobalTheory.Forms.exists_linearMap_lift_of_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:32:04.135211+00:00
-- url     : https://prove2.me/theorems/265f7e8b-c1b7-5ac5-a959-071b55772251
-- title:
--   Forms: exists linear Map lift of int
-- statement:
--   The Forms construction uses the exists linear Map lift of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L34-L40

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
variable (O : Type*) [CommRing O] (X : Type*) [AddCommGroup X] [Module O X]
variable {O X}

theorem GlobalTheory.Forms.exists_linearMap_lift_of_int [IsDedekindDomain O] [Module.Finite ℤ O] [Module.Finite ℤ X]
    [Module.IsTorsionFree ℤ X] {N N' : Type*} [AddCommGroup N] [Module O N] [AddCommGroup N']
    [Module O N'] (p : N →ₗ[O] N') (hp : Function.Surjective p) (f : X →ₗ[O] N') :
    ∃ g : X →ₗ[O] N, ∀ x, p (g x) = f x := by sorry
