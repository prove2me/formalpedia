-- Prove2me | Theorems.hex_37.hex_2e.Thm_GlobalTheory_EtalePolyDvr_isDiscreteValuationRing_atPrime_of_etale_polynomial
-- name    : GlobalTheory.EtalePolyDvr.isDiscreteValuationRing_atPrime_of_etale_polynomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:30:54.256391+00:00
-- url     : https://prove2.me/theorems/372e9439-467c-5472-807d-c1c754c46cb7
-- title:
--   Etale Poly Dvr: is Discrete Valuation Ring at Prime of etale polynomial
-- statement:
--   The Etale Poly Dvr construction uses the is Discrete Valuation Ring at Prime of etale polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveDegreeUnique.lean#L8-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveDegreeUnique.lean#L8-L137

import Mathlib
import Definitions.hex_5c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulPowOfMaximalIdealEqSpan
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_e2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveDegreeUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.EtalePolyDvr

theorem GlobalTheory.EtalePolyDvr.isDiscreteValuationRing_atPrime_of_etale_polynomial :
    ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (E : Type) [CommRing E] [Algebra A[X] E] [Algebra A E] [IsScalarTower A A[X] E]
    [Algebra.Etale A[X] E] (Q : Ideal E) [Q.IsPrime] (P : Ideal (Localization.AtPrime Q)) [P.IsPrime]
    (p : Ideal A) [p.IsPrime], p.height = 1 →
    P.comap (algebraMap A[X] (Localization.AtPrime Q)) = p.map (Polynomial.C : A →+* A[X]) →
    (∃ _ : IsDomain (Localization.AtPrime P), IsDiscreteValuationRing (Localization.AtPrime P)) ∧
      ∀ π : A, Irreducible (algebraMap A (Localization.AtPrime p) π) →
        Irreducible (algebraMap A (Localization.AtPrime P) π) := by sorry
