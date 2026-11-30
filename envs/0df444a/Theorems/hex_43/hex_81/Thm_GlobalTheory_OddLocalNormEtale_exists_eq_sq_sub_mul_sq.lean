-- Prove2me | Theorems.hex_43.hex_81.Thm_GlobalTheory_OddLocalNormEtale_exists_eq_sq_sub_mul_sq
-- name    : GlobalTheory.OddLocalNormEtale.exists_eq_sq_sub_mul_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:59:11.070727+00:00
-- url     : https://prove2.me/theorems/438102eb-58b2-57b2-8129-4c43b0a99d66
-- title:
--   Odd Local Norm Etale: exists eq sq sub mul sq
-- statement:
--   The Odd Local Norm Etale construction uses the exists eq sq sub mul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSqSubMulSq.lean#L8-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSqSubMulSq.lean#L8-L42

import Mathlib
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMonicPolynomialOfUnitRelation
import Definitions.hex_f4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSqSubMulSq
import Theorems.hex_38.hex_33.Thm_GlobalTheory_OddLocalNorm_exists_eq_sq_sub_mul_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalTheory GlobalTheory.OddLocalNormEtale

theorem GlobalTheory.OddLocalNormEtale.exists_eq_sq_sub_mul_sq : ∀ (L : Type) [CommRing L] [IsReduced L] [Algebra ℚ L] [FiniteDimensional ℚ L] (v : IsDedekindDomain.HeightOneSpectrum ℤ), v.asIdeal ≠ Ideal.span {2} →
    ∀ m m' d d' : v.adicCompletion ℚ ⊗[ℚ] L, m * m' = 1 → d * d' = 1 →
    (∃ f : Polynomial (v.adicCompletion ℚ), f.Monic ∧ (∀ i, f.coeff i ∈ v.adicCompletionIntegers ℚ) ∧ Polynomial.aeval m f = 0) → (∃ f : Polynomial (v.adicCompletion ℚ), f.Monic ∧ (∀ i, f.coeff i ∈ v.adicCompletionIntegers ℚ) ∧ Polynomial.aeval m' f = 0) → (∃ f : Polynomial (v.adicCompletion ℚ), f.Monic ∧ (∀ i, f.coeff i ∈ v.adicCompletionIntegers ℚ) ∧ Polynomial.aeval d f = 0) → (∃ f : Polynomial (v.adicCompletion ℚ), f.Monic ∧ (∀ i, f.coeff i ∈ v.adicCompletionIntegers ℚ) ∧ Polynomial.aeval d' f = 0) →
    ∃ a b : v.adicCompletion ℚ ⊗[ℚ] L, m = a * a - d * (b * b) := by sorry
