-- Prove2me | Theorems.hex_16.hex_6d.Thm_GlobalTheory_T_isScalarMulIntegral_of_conj_integral_generators
-- name    : GlobalTheory.T.isScalarMulIntegral_of_conj_integral_generators
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:40:26.670142+00:00
-- url     : https://prove2.me/theorems/166d1edd-9c60-54b1-8ab6-a117a18c5d50
-- title:
--   T: is Scalar Mul Integral of conj integral generators
-- statement:
--   The T construction uses the is Scalar Mul Integral of conj integral generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfConjIntegralGeneratorsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfConjIntegralGeneratorsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfConjIntegralGenerators
import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfConjIntegralGeneratorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isScalarMulIntegral_of_conj_integral_generators : ∀ (K : Type) [Field K] (O : ValuationSubring K) (n : ℕ) (m : GL (Fin n) K) (T : Set (GL (Fin n) O)), Algebra.adjoin O ((fun x : GL (Fin n) O => (x : Matrix (Fin n) (Fin n) O)) '' T) = ⊤ → (∀ x ∈ T, ∃ x' : GL (Fin n) O, bc O.subtype x' = m * bc O.subtype x * m⁻¹) → IsScal O m := by sorry
