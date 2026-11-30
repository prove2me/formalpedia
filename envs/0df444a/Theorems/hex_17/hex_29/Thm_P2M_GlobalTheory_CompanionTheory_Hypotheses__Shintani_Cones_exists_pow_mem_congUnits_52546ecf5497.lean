-- Prove2me | Theorems.hex_17.hex_29.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_exists_pow_mem_congUnits_52546ecf5497
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_exists_pow_mem_congUnits_52546ecf5497
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:13:57.874845+00:00
-- url     : https://prove2.me/theorems/17293bce-d5c1-4d5a-aaba-86b17621aa03
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones exists pow mem cong Units 52546ecf5497: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones exists pow mem cong Units 52546ecf
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones exists pow mem cong Units 52546ecf5497 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones exists pow mem cong Units 52546ecf5497 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitPowerInCongruence.lean#L14-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitPowerInCongruence.lean#L14-L32

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitPowerInCongruence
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_exists_pow_mem_congUnits_52546ecf5497 : ∀ (F : Type) [Field F] [NumberField F] (𝔣 : Ideal (𝓞 F)), 𝔣 ≠ ⊥ →
    ∃ e : ℕ, 0 < e ∧ ∀ u : (𝓞 F)ˣ, u ^ e ∈ congUnits 𝔣 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«exists_pow_mem_congUnits» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_exists_pow_mem_congUnits_52546ecf5497
