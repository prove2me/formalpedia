-- Prove2me | Theorems.hex_27.hex_62.Thm_GlobalTheory_CompanionTheory_MultOne_ShortSecondWeights_cyc_eq
-- name    : GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights.cyc_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:35:32.815258+00:00
-- url     : https://prove2.me/theorems/27620a3c-2fef-472d-a68d-9d8c6db69015
-- title:
--   Short Second Weights: cyc eq
-- statement:
--   The Short Second Weights construction uses the cyc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CyclicStandardTournament.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CyclicStandardTournament.lean#L58-L63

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

theorem GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights.cyc_eq {t : Fin n → Fin n → ℝ} (h : IsT t) (a c : Fin n) : cyc t a a c = if c = a then 0 else 1 := by sorry
