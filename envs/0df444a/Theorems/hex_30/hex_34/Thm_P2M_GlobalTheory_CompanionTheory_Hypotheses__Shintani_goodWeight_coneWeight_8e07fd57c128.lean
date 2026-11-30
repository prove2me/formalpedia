-- Prove2me | Theorems.hex_30.hex_34.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_goodWeight_coneWeight_8e07fd57c128
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_goodWeight_coneWeight_8e07fd57c128
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:09:40.687736+00:00
-- url     : https://prove2.me/theorems/3034b680-ae05-5502-9457-b77885cca268
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani good Weight cone Weight 8e07fd57c128: P2 M Global Theory Companion Theory Hypotheses  Shintani good Weight cone Weight 8e07fd57c128
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani good Weight cone Weight 8e07fd57c128 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani good Weight cone Weight 8e07fd57c128 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L73-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L73-L92

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_goodWeight_coneWeight_8e07fd57c128 {𝔠 𝔟 : Ideal (𝓞 F)} (hb : 𝔟 ≠ ⊥) (hl : (Ideal.absNorm 𝔠).Prime) {r : ℕ} {y : 𝓞 F}
    {v : Fin r → 𝓞 F} (hy : y ∈ 𝔟) (hv : ∀ i, v i ∈ 𝔟) (hv' : ∀ i, v i ∉ 𝔠 * 𝔟) :
    GoodWeight (Ideal.absNorm 𝔠) (coneWeight (Ideal.absNorm 𝔠) (𝔠 * 𝔟) y v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«goodWeight_coneWeight» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_goodWeight_coneWeight_8e07fd57c128
