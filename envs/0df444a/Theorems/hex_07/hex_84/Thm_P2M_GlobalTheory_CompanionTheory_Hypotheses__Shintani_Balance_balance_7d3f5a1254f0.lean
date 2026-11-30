-- Prove2me | Theorems.hex_07.hex_84.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Balance_balance_7d3f5a1254f0
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Balance_balance_7d3f5a1254f0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:07:50.909135+00:00
-- url     : https://prove2.me/theorems/07842d21-be46-5427-91c2-fee902f91da7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Balance balance 7d3f5a1254f0: P2 M Global Theory Companion Theory Hypotheses  Shintani Balance balance 7d3f5a1254f0
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Balance balance 7d3f5a1254f0 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Balance balance 7d3f5a1254f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PlaceApply.lean#L45-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PlaceApply.lean#L45-L121

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_db.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitPowerInCongruenceStatement
import Definitions.hex_8f.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitLogLatticeBoundedTranslateStatement
import Definitions.hex_a0.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PlaceApply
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Balance

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Balance_balance_7d3f5a1254f0 : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔣 : Ideal (𝓞 F)), 𝔣 ≠ ⊥ →
    ∃ M : ℝ, ∀ x : F, TotPos F x → ∃ u : (𝓞 F)ˣ, u ∈ congUnits 𝔣 ∧
      ∀ σ τ : F →+* ℝ, σ (((u : 𝓞 F) : F) * x) ≤ M * τ (((u : 𝓞 F) : F) * x) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Balance».«balance» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Balance_balance_7d3f5a1254f0
