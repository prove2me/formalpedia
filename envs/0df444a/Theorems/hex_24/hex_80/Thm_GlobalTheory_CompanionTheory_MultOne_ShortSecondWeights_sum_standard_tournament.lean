-- Prove2me | Theorems.hex_24.hex_80.Thm_GlobalTheory_CompanionTheory_MultOne_ShortSecondWeights_sum_standard_tournament
-- name    : GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights.sum_standard_tournament
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:07:27.04419+00:00
-- url     : https://prove2.me/theorems/24809bc9-3e21-542e-a8f1-f40be6db928f
-- title:
--   Short Second Weights: sum standard tournament
-- statement:
--   The Short Second Weights construction uses the sum standard tournament property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CyclicStandardTournament.lean#L116-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CyclicStandardTournament.lean#L116-L126

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_cd.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicStandardTournament
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MultOne GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights.sum_standard_tournament (c : Fin n) : ∑ b, t0 c b = 2 * rhoV n c := by sorry
