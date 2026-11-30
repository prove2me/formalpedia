-- Prove2me | Theorems.hex_42.hex_75.Thm_P2M_GroundTheory_Automorphic_ArchWhittakerC_PW_Lam_class__8afeb306a620
-- name    : P2M_GroundTheory_Automorphic_ArchWhittakerC_PW_Lam_class__8afeb306a620
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:22.093943+00:00
-- url     : https://prove2.me/theorems/427559be-fc8a-5309-b279-903d595d3408
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker C PW Lam class  8afeb306a620: P2 M Ground Theory Automorphic Arch Whittaker C PW Lam class  8afeb306a620
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker C PW Lam class  8afeb306a620 construction uses the P2 M Ground Theory Automorphic Arch Whittaker C PW Lam class  8afeb306a620 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L111-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L111-L119

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial
variable (g : U2 → ℂ)
variable {g}

theorem P2M_GroundTheory_Automorphic_ArchWhittakerC_PW_Lam_class__8afeb306a620 (hg : Continuous g) {N : ℕ}
    (hS : ∀ α β γ δ : ℕ, α + β + γ + δ < N → ∀ q : ℤ, abelian₂ g q (mono α β γ δ) = 0)
    (q : ℤ) {α β γ δ α' β' γ' δ' : ℕ} (hN : α + β + γ + δ = N) (hN' : α' + β' + γ' + δ' = N)
    (h1 : α + β = α' + β') (h2 : γ + δ = γ' + δ') (h3 : β + δ = β' + δ') :
    abelian₂ g q (mono α' β' γ' δ') = abelian₂ g q (mono α β γ δ) := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittakerC».«PW».«Lam_class'» := P2M_GroundTheory_Automorphic_ArchWhittakerC_PW_Lam_class__8afeb306a620
