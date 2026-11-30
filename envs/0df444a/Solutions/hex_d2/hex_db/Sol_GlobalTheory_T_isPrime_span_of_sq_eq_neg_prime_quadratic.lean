-- Prove2me | solution 1 for GlobalTheory.T.isPrime_span_of_sq_eq_neg_prime_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:59:29.155138+00:00
-- url     : https://prove2.me/submissions/7bb17c2b-20a3-4218-b0a9-954019b0a860

import Mathlib
import Definitions.hex_1e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimeSpanOfSqEqNegPrime
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_f1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimeSpanOfSqEqNegPrimeStatement
import Theorems.hex_d4.hex_84.Thm_GlobalTheory_CMModel_isPrime_span_of_sq_eq_neg_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (K : Type) [Field K] [NumberField K] (y : 𝓞 K), p.Prime → Module.finrank ℚ K = 2 → y ^ 2 = -(p : 𝓞 K) → (Ideal.span {y}).IsPrime := by
  first | exact @GlobalTheory.CMModel.isPrime_span_of_sq_eq_neg_prime | exact GlobalTheory.CMModel.isPrime_span_of_sq_eq_neg_prime | (intros; apply GlobalTheory.CMModel.isPrime_span_of_sq_eq_neg_prime <;> assumption)
end _root_.GlobalTheory.T
