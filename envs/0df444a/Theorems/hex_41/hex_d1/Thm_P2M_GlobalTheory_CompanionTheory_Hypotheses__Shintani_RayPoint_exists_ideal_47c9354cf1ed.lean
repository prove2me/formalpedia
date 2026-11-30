-- Prove2me | Theorems.hex_41.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_exists_ideal_47c9354cf1ed
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_exists_ideal_47c9354cf1ed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:44.475756+00:00
-- url     : https://prove2.me/theorems/41d1218b-386e-5e27-aca7-e34307a99c30
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Ray Point exists ideal 47c9354cf1ed: P2 M Global Theory Companion Theory Hypotheses  Shintani Ray Point exists ideal 47c9354cf1ed
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Ray Point exists ideal 47c9354cf1ed construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Ray Point exists ideal 47c9354cf1ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L69-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L69-L85

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_exists_ideal_47c9354cf1ed [IsTotallyReal F] {𝔣 𝔞 𝔟 : Ideal (𝓞 F)} {x₀ ξ : 𝓞 F} (hx0 : x₀ ≠ 0) (hx1 : x₀ - 1 ∈ 𝔣)
    (hxp : TotPos F (x₀ : F)) (hab : 𝔞 * 𝔟 = Ideal.span {x₀}) (h : RayPoint 𝔣 𝔟 ξ) :
    ∃ I : Ideal (𝓞 F), (CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞) ∧ I * 𝔟 = Ideal.span {ξ} := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«RayPoint».«exists_ideal» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_exists_ideal_47c9354cf1ed
