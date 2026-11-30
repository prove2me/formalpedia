-- Prove2me | Theorems.hex_2e.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_embedding_unit_le_abs_adb041631b69
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_embedding_unit_le_abs_adb041631b69
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:08:54.136117+00:00
-- url     : https://prove2.me/theorems/2ed1d72e-95aa-59da-aa94-01ec6d0622d0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani embedding unit le abs adb041631b69: P2 M Global Theory Companion Theory Hypotheses  Shintani embedding unit le abs adb041631b69
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani embedding unit le abs adb041631b69 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani embedding unit le abs adb041631b69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteUnitsBoundedEmbeddingRatio.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteUnitsBoundedEmbeddingRatio.lean#L15-L34

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference
import Definitions.hex_29.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteUnitsBoundedEmbeddingRatio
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
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_embedding_unit_le_abs_adb041631b69 {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {R : ℝ} {u : (𝓞 F)ˣ}
    (hu : TotPos F ((u : 𝓞 F) : F)) (hR : ∀ σ τ : F →+* ℝ, σ ((u : 𝓞 F) : F) ≤ R * τ ((u : 𝓞 F) : F))
    (σ : F →+* ℝ) : σ ((u : 𝓞 F) : F) ≤ |R| := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«embedding_unit_le_abs» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_embedding_unit_le_abs_adb041631b69
