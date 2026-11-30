-- Prove2me | Theorems.hex_02.hex_57.Thm_GlobalTheory_CompanionTheory_WaveAll_cutSec_mem
-- name    : GlobalTheory.CompanionTheory.WaveAll.cutSec_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:55:09.494428+00:00
-- url     : https://prove2.me/theorems/0257345a-c5c4-5b10-9a20-5e73dc6bb912
-- title:
--   Wave All: cut Sec mem
-- statement:
--   The Wave All construction uses the cut Sec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L179-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L179-L182

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveAll
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveAll.cutSec_mem (hL : LgFacts) {E : KMod n} {f : Mat n → E.V} (hf : f ∈ CE E) (R : ℝ) : cutSec R f ∈ CE E := by sorry
