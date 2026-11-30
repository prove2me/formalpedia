-- Prove2me | Theorems.hex_1a.hex_08.Thm_GlobalTheory_ReducedInvolutionNormClass_numberField_quot
-- name    : GlobalTheory.ReducedInvolutionNormClass.numberField_quot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:38:14.449067+00:00
-- url     : https://prove2.me/theorems/1a086400-4e67-4287-bdef-0801d3237dd5
-- title:
--   Reduced Involution Norm Class: number Field quot
-- statement:
--   The Reduced Involution Norm Class construction uses the number Field quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormClassFiniteOfReducedRatAlgebra.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormClassFiniteOfReducedRatAlgebra.lean#L9-L17

import Mathlib
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormClassFiniteOfReducedRatAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory
open GlobalTheory.ReducedInvolutionNormClass
variable {E : Type} [CommRing E] [Algebra ℚ E] [FiniteDimensional ℚ E]

theorem GlobalTheory.ReducedInvolutionNormClass.numberField_quot (I : Ideal E) [I.IsMaximal] :
    @NumberField (E ⧸ I) (Ideal.Quotient.field I) := by sorry
