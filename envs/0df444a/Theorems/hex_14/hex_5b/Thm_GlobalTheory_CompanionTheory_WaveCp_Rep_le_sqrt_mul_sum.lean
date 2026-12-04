-- Prove2me | Theorems.hex_14.hex_5b.Thm_GlobalTheory_CompanionTheory_WaveCp_Rep_le_sqrt_mul_sum
-- name    : GlobalTheory.CompanionTheory.WaveCp.Rep.le_sqrt_mul_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:56:19.8718+00:00
-- url     : https://prove2.me/theorems/145bc970-b01e-54f8-8285-b987bf8f7a30
-- title:
--   Rep: le sqrt mul sum
-- statement:
--   The Rep construction uses the le sqrt mul sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeSqrtMulSum.lean#L134-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeSqrtMulSum.lean#L134-L149

import Mathlib
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_a3.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LTLTInv
import Definitions.hex_1f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRepUnique
import Definitions.hex_b2.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLpTwoOfCpt
import Definitions.hex_86.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeSqrtMulSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveCp.Rep.le_sqrt_mul_sum {ι : Type} {S : Finset ι} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {t C : ℝ} (ht : 0 ≤ t)
    (h : t ^ 2 ≤ C * ∑ i ∈ S, a i ^ 2) : t ≤ Real.sqrt (max C 0) * ∑ i ∈ S, a i := by sorry
