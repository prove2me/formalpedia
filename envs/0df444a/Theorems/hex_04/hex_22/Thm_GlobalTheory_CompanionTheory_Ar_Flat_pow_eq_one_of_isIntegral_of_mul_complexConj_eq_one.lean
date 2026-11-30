-- Prove2me | Theorems.hex_04.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Flat_pow_eq_one_of_isIntegral_of_mul_complexConj_eq_one
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.pow_eq_one_of_isIntegral_of_mul_complexConj_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:04:56.785015+00:00
-- url     : https://prove2.me/theorems/0422d932-d58a-414e-9c7f-45dcfd4c354a
-- title:
--   Flat: pow eq one of is Integral of mul complex Conj eq one
-- statement:
--   The Flat construction uses the pow eq one of is Integral of mul complex Conj eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PowEqOneOfIsIntegralOfMulComplexConjEqOne.lean#L6-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PowEqOneOfIsIntegralOfMulComplexConjEqOne.lean#L6-L20

import Mathlib
import Definitions.hex_c4.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowEqOneOfIsIntegralOfMulComplexConjEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.pow_eq_one_of_isIntegral_of_mul_complexConj_eq_one :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (u : E), IsIntegral ℤ u →
      u * IsCMField.complexConj E u = 1 → ∃ n : ℕ, 0 < n ∧ u ^ n = 1 := by sorry
