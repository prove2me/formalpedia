-- Prove2me | Theorems.hex_2b.hex_97.Thm_GlobalTheory_CompanionTheory_ThetaAvg_eq_zero_of_orth
-- name    : GlobalTheory.CompanionTheory.ThetaAvg.eq_zero_of_orth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:40.10711+00:00
-- url     : https://prove2.me/theorems/2b97e755-445f-50d2-8f9d-68dfe984dc8f
-- title:
--   Theta Avg: eq zero of orth
-- statement:
--   The Theta Avg construction uses the eq zero of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RationalUnitsHaarCharacterOne.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RationalUnitsHaarCharacterOne.lean#L16-L20

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_09.hex_79.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherExtra
import Definitions.hex_96.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOne
import Theorems.hex_8e.hex_3e.Thm_UpperTheory_Reformulated_B_Qo7_eq_zero_of_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Pointwise Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaAvg

theorem GlobalTheory.CompanionTheory.ThetaAvg.eq_zero_of_orth {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (S : Set C(K, ℂ)) (h1 : 1 ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hstar : ∀ a ∈ S, star a ∈ S)
    (hsep : ∀ x y : K, x ≠ y → ∃ a ∈ S, a x ≠ a y) (f : C(K, ℂ)) (hf : ∀ a ∈ S, ∫ x, a x * f x ∂μ = 0) : f = 0 := by sorry
