-- Prove2me | Theorems.hex_33.hex_45.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_finRay_8a7a586f74cd
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_finRay_8a7a586f74cd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:44.973118+00:00
-- url     : https://prove2.me/theorems/334580c3-a73a-519b-a6ba-499964ce1188
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani fin Ray 8a7a586f74cd: P2 M Global Theory Companion Theory Hypotheses  Shintani fin Ray 8a7a586f74cd
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani fin Ray 8a7a586f74cd construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani fin Ray 8a7a586f74cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassGroupFiniteRepresentatives.lean#L86-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassGroupFiniteRepresentatives.lean#L86-L213

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_37.hex_c4.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_TotallyComplexOfNoReal
import Definitions.hex_fb.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassGroupFiniteRepresentatives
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_finRay_8a7a586f74cd (F : Type) [Field F] [NumberField F] (𝔣 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥) :
    ∃ S : Finset (Ideal (𝓞 F)), (∀ a ∈ S, CoprimeTo F 𝔣 a) ∧ (∀ a ∈ S, ∀ b ∈ S, RayRel F 𝔣 a b → a = b) ∧
      ∀ I, CoprimeTo F 𝔣 I → ∃ a ∈ S, RayRel F 𝔣 I a := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«finRay» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_finRay_8a7a586f74cd
