-- Prove2me | Theorems.hex_08.hex_6a.Thm_GlobalTheory_StdAtPrime_bnd_of_integral_over_prime
-- name    : GlobalTheory.StdAtPrime.bnd_of_integral_over_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:05:58.031527+00:00
-- url     : https://prove2.me/theorems/086aed0f-c690-5263-913e-4d7915801a77
-- title:
--   Std At Prime: bnd of integral over prime
-- statement:
--   The Std At Prime construction uses the bnd of integral over prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicMatrixBoundedDenominatorPrimeToOfIntegral.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicMatrixBoundedDenominatorPrimeToOfIntegral.lean#L8-L24

import Mathlib
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BndMul
import Definitions.hex_12.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBoundedPrimeToDenomGLAndInvOfEqOneOffFinite
import Definitions.hex_80.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicMatrixBoundedDenominatorPrimeToOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.StdAtPrime

theorem GlobalTheory.StdAtPrime.bnd_of_integral_over_prime : ∀ {E : Type} [Field E] [NumberField E] (p : ℕ), p.Prime → ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E)), (∀ Q : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ Q.asIdeal → ∀ i j, Valued.v ((A i j) Q) ≤ 1) → GlobalTheory.StdAtPrime.Bnd p A := by sorry
