-- Prove2me | Theorems.hex_2d.hex_ff.Thm_GlobalTheory_Forms_torsion_eq_bot_of_int
-- name    : GlobalTheory.Forms.torsion_eq_bot_of_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:34:19.041883+00:00
-- url     : https://prove2.me/theorems/2dffb701-5b64-45cb-a4c2-c5c1ccca3c8f
-- title:
--   Forms: torsion eq bot of int
-- statement:
--   The Forms construction uses the torsion eq bot of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L12-L22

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

theorem GlobalTheory.Forms.torsion_eq_bot_of_int [IsDomain O] [Module.Finite ℤ O]
    [Module.IsTorsionFree ℤ X] : Submodule.torsion O X = ⊥ := by sorry
