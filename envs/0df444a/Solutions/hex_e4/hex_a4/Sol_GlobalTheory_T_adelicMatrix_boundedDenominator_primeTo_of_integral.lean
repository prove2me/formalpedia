-- Prove2me | solution 1 for GlobalTheory.T.adelicMatrix_boundedDenominator_primeTo_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:34:42.762006+00:00
-- url     : https://prove2.me/submissions/8fa667c8-8c9b-4fa5-b6b7-e89ce18d2143

import Mathlib
import Definitions.hex_80.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicMatrixBoundedDenominatorPrimeToOfIntegral
import Mathlib
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BndMul
import Definitions.hex_12.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBoundedPrimeToDenomGLAndInvOfEqOneOffFinite
import Definitions.hex_1d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicMatrixBoundedDenominatorPrimeToOfIntegralStatement
import Theorems.hex_08.hex_6a.Thm_GlobalTheory_StdAtPrime_bnd_of_integral_over_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] (p : ℕ), p.Prime → ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E)), (∀ Q : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ Q.asIdeal → ∀ i j, Valued.v ((A i j) Q) ≤ 1) → GlobalTheory.StdAtPrime.Bnd p A := by
  first | exact @GlobalTheory.StdAtPrime.bnd_of_integral_over_prime | exact GlobalTheory.StdAtPrime.bnd_of_integral_over_prime | (intros; apply GlobalTheory.StdAtPrime.bnd_of_integral_over_prime <;> assumption)
end _root_.GlobalTheory.T
