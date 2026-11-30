-- Prove2me | Theorems.hex_20.hex_75.Thm_GlobalTheory_pi_eq_pow_ramificationIdx_mul_unit
-- name    : GlobalTheory.pi_eq_pow_ramificationIdx_mul_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:34:28.80107+00:00
-- url     : https://prove2.me/theorems/2075c95f-6cde-4d52-8dab-69b4f47391c7
-- title:
--   Global Theory: pi eq pow ramification Idx mul unit
-- statement:
--   The Global Theory construction uses the pi eq pow ramification Idx mul unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizerEqPowRamificationIdxMulUnitIntegralCl.lean#L6-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizerEqPowRamificationIdxMulUnitIntegralCl.lean#L6-L46

import Mathlib
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerEqPowRamificationIdxMulUnitIntegralCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.pi_eq_pow_ramificationIdx_mul_unit
    (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : S) (e : ℕ) (D : Type) [CommRing D] [Algebra S D]
    (P : Ideal (integralClosure S L)) [P.IsMaximal] :
    Irreducible π → algebraMap S (integralClosure S L) π ∈ P →
      ∃ ϖ : Localization.AtPrime P, Irreducible ϖ ∧ ∃ u : (Localization.AtPrime P)ˣ,
        algebraMap S (Localization.AtPrime P) π = ϖ ^ P.ramificationIdx S * (u : Localization.AtPrime P) := by sorry
