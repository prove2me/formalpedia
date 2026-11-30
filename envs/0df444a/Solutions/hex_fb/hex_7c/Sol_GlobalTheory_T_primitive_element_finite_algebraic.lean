-- Prove2me | solution 1 for GlobalTheory.T.primitive_element_finite_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:03:25.516345+00:00
-- url     : https://prove2.me/submissions/6e6e427c-a26d-4622-9bed-80b71b5b18dd

import Mathlib
import Definitions.hex_e4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementFiniteAlgebraic
import Mathlib
import Definitions.hex_96.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementFiniteAlgebraicStatement
import Theorems.hex_88.hex_b1.Thm_GlobalTheory_exists_primitive_element_of_isAlgebraic_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K C : Type) [Field K] [CharZero K] [Field C] [Algebra K C] (m : ℕ) (a : Fin m → C), (∀ j, IsAlgebraic K (a j)) → ∃ α : C, IsAlgebraic K α ∧ ∀ j, a j ∈ IntermediateField.adjoin K {α} := by
  first | exact @GlobalTheory.exists_primitive_element_of_isAlgebraic_fin | exact GlobalTheory.exists_primitive_element_of_isAlgebraic_fin | (intros; apply GlobalTheory.exists_primitive_element_of_isAlgebraic_fin <;> assumption)
end _root_.GlobalTheory.T
