-- Prove2me | Theorems.hex_45.hex_50.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_zpow_le_two_pow_mul_a21936ad1f8e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_zpow_le_two_pow_mul_a21936ad1f8e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:07:35.738122+00:00
-- url     : https://prove2.me/theorems/4550fd2c-d125-58aa-9049-f207f326a348
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay zpow le two pow mul a21936ad1f8e: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay zpow le two pow mul
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay zpow le two pow mul a21936ad1f8e construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay zpow le two pow mul a21936ad1f8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniValuesNegativeIntegersRational.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniValuesNegativeIntegersRational.lean#L15-L28

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_0b.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesDerivativeGrowthBoundStatement
import Definitions.hex_c3.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesRealDerivativeFormulaStatement
import Definitions.hex_cd.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ShintaniValuesNegativeIntegersRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.DiffDecay

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_zpow_le_two_pow_mul_a21936ad1f8e {E u : ℝ} (hE : 0 < E) (h1 : E ≤ u) (h2 : u ≤ 2 * E) (z : ℤ) :
    u ^ z ≤ 2 ^ z.natAbs * E ^ z := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«DiffDecay».«zpow_le_two_pow_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_zpow_le_two_pow_mul_a21936ad1f8e
