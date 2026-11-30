-- Prove2me | solution 1 for GlobalTheory.T.exists_monic_irreducible_integral_primitive_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:13:15.744025+00:00
-- url     : https://prove2.me/submissions/967abd0a-f9d3-443b-9009-74adfb206006

import Mathlib
import Definitions.hex_88.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMonicIrreducibleIntegralPrimitiveElement
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMonicIrreducibleIntegralPrimitiveElementStatement
import Theorems.hex_fd.hex_08.Thm_GlobalTheory_FunctionFieldPrimitive_exists_integral_primitive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [CharZero F] {L : Type} [Field L] [Algebra F L] (t : L), Transcendental F t → FiniteDimensional (IntermediateField.adjoin F {t}) L → ∃ (Φ : Polynomial (Polynomial F)) (ω : L), Φ.Monic ∧ Irreducible Φ ∧ Φ.eval₂ (Polynomial.aeval t).toRingHom ω = 0 ∧ ∀ x : L, ∃ Q : Polynomial F, Q ≠ 0 ∧ ∃ R : Polynomial (Polynomial F), Polynomial.aeval t Q * x = R.eval₂ (Polynomial.aeval t).toRingHom ω := by
  first | exact @GlobalTheory.FunctionFieldPrimitive.exists_integral_primitive | exact GlobalTheory.FunctionFieldPrimitive.exists_integral_primitive | (intros; apply GlobalTheory.FunctionFieldPrimitive.exists_integral_primitive <;> assumption)
end _root_.GlobalTheory.T
