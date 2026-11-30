-- Prove2me | Theorems.hex_24.hex_9f.Thm_GlobalTheory_Forms_isTorsionFree_balTensor
-- name    : GlobalTheory.Forms.isTorsionFree_balTensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:32:10.106028+00:00
-- url     : https://prove2.me/theorems/249fa0be-0ff9-5f3b-84c6-3226e0571981
-- title:
--   Forms: is Torsion Free bal Tensor
-- statement:
--   The Forms construction uses the is Torsion Free bal Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L220-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L220-L224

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

theorem GlobalTheory.Forms.isTorsionFree_balTensor {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] [Module.IsTorsionFree ℤ O] :
    Module.IsTorsionFree ℤ ((X ⊗[ℤ] X) ⧸ balTensorRel O X) := by sorry
