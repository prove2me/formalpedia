-- Prove2me | Theorems.hex_43.hex_3c.Thm_UpperTheory_finite_kummerSelmer_on_prime_stratum
-- name    : UpperTheory.finite_kummerSelmer_on_prime_stratum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:13:29.050988+00:00
-- url     : https://prove2.me/theorems/433c0a65-c9a1-5d28-b8bc-d2a6416d7bcf
-- title:
--   Upper Theory: finite kummer Selmer on prime stratum
-- statement:
--   The Upper Theory construction uses the finite kummer Selmer on prime stratum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteKummerSelmerOnPrimeStratum.lean#L71-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteKummerSelmerOnPrimeStratum.lean#L71-L267

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_40.hex_47.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SpecializationTensorRingHomProperties
import Definitions.hex_15.hex_27.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsSpecializationOfEvalNeZero
import Definitions.hex_f5.hex_e4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TensorDedekindLocalUniformizer
import Definitions.hex_f9.hex_2d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKummerSelmerOnPrimeStratum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.FunctionField UpperTheory.Et.Sel
open scoped TensorProduct

theorem UpperTheory.finite_kummerSelmer_on_prime_stratum :
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [IsFunctionField k K] (q : ℕ) [NeZero q], Charts k K q → ∀ (n : ℕ) (v : Fin n → K) (I : Ideal (MvPolynomial (Fin n) k)), I.IsPrime → ∃ g ∉ I, FinCls q {f | f ∈ SelAll k K q ∧ ∃ c : Fin n → k, (f : K) = ∑ i, c i • v i ∧ (∀ p ∈ I, MvPolynomial.eval c p = 0) ∧ MvPolynomial.eval c g ≠ 0} := by sorry
