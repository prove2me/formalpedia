-- Prove2me | Theorems.hex_1a.hex_3c.Thm_GlobalTheory_CompanionTheory_AdelicHeis_norm_eq_one
-- name    : GlobalTheory.CompanionTheory.AdelicHeis.norm_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:01:29.995557+00:00
-- url     : https://prove2.me/theorems/1a3c0a91-9304-54c8-bfd5-11b0fb073f95
-- title:
--   Adelic Heis: norm eq one
-- statement:
--   The Adelic Heis construction uses the norm eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionNonzeroAdmissible.lean#L68-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionNonzeroAdmissible.lean#L68-L91

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Theorems.hex_1d.hex_b7.Thm_GlobalTheory_WeilM_IsUnitaryOn_norm_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Topology Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicHeis
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.AdelicHeis.norm_eq_one (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ) (hψ : Continuous ψ)
    (hF : ∀ a : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) a) = 1) (x : AdeleRing (𝓞 F) F) : ‖ψ x‖ = 1 := by sorry
