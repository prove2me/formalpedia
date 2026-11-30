-- Prove2me | Theorems.hex_0d.hex_15.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_totPos_conePt_ae0b8277b65f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_totPos_conePt_ae0b8277b65f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:20:00.237294+00:00
-- url     : https://prove2.me/theorems/0d15609c-0b7c-5f94-ae9b-609ab819aa9a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani tot Pos cone Pt ae0b8277b65f: P2 M Global Theory Companion Theory Hypotheses  Shintani tot Pos cone Pt ae0b8277b65f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani tot Pos cone Pt ae0b8277b65f construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani tot Pos cone Pt ae0b8277b65f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L140-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L140-L143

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_totPos_conePt_ae0b8277b65f {r : ℕ} {y : 𝓞 F} {v : Fin r → 𝓞 F} (hy : TotPos F (y : F)) (hv : ∀ i, TotPos F (v i : F))
    (m : Fin r → ℕ) : TotPos F (conePt y v m : F) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«totPos_conePt» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_totPos_conePt_ae0b8277b65f
