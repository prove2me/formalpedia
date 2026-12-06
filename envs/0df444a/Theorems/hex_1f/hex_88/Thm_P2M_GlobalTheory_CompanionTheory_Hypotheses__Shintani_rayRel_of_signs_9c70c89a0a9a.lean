-- Prove2me | Theorems.hex_1f.hex_88.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_rayRel_of_signs_9c70c89a0a9a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_rayRel_of_signs_9c70c89a0a9a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:19.783454+00:00
-- url     : https://prove2.me/theorems/1f88c6a5-078b-5253-b5c2-39fe680ae7d7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani ray Rel of signs 9c70c89a0a9a: P2 M Global Theory Companion Theory Hypotheses  Shintani ray Rel of signs 9c70c89a0a9a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani ray Rel of signs 9c70c89a0a9a construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani ray Rel of signs 9c70c89a0a9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassGroupFiniteRepresentatives.lean#L19-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassGroupFiniteRepresentatives.lean#L19-L84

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_rayRel_of_signs_9c70c89a0a9a (𝔣 I J R : Ideal (𝓞 F)) (a a' b b' : 𝓞 F) (ha0 : a ≠ 0) (ha0' : a' ≠ 0) (hb0 : b ≠ 0) (hb0' : b' ≠ 0)
    (hb1 : b - 1 ∈ 𝔣) (hb1' : b' - 1 ∈ 𝔣) (haq : Ideal.span {a} ⊔ 𝔣 = ⊤) (haa : a - a' ∈ 𝔣)
    (hs : ∀ σ : F →+* ℝ, 0 < σ ((a * b : 𝓞 F) : F) ↔ 0 < σ ((a' * b' : 𝓞 F) : F))
    (e1 : Ideal.span {a} * I = Ideal.span {b} * R) (e2 : Ideal.span {a'} * J = Ideal.span {b'} * R) :
    RayRel F 𝔣 I J := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«rayRel_of_signs» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_rayRel_of_signs_9c70c89a0a9a
