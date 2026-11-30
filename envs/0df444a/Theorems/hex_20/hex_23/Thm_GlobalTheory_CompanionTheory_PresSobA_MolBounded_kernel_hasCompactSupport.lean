-- Prove2me | Theorems.hex_20.hex_23.Thm_GlobalTheory_CompanionTheory_PresSobA_MolBounded_kernel_hasCompactSupport
-- name    : GlobalTheory.CompanionTheory.PresSobA.MolBounded.kernel_hasCompactSupport
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:09:09.096874+00:00
-- url     : https://prove2.me/theorems/2023d4c8-903f-53e4-b756-33ae183c213b
-- title:
--   Mol Bounded: kernel has Compact Support
-- statement:
--   The Mol Bounded construction uses the kernel has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationEvaluationContinuous.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationEvaluationContinuous.lean#L20-L41

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_f0.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationEvaluationContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA GlobalTheory.CompanionTheory.PresSobA.MolBounded
open GlobalTheory.CompanionTheory.SobGL.HaarDom
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresSobA.MolBounded.kernel_hasCompactSupport {φ : Mat n → ℝ} (hφ : IsTest φ) {z : Mat n} (hz : z ∈ GLs n) :
    HasCompactSupport fun u : G n => φ (z * (u⁻¹ : G n).val) := by sorry
