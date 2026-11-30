-- Prove2me | Theorems.hex_31.hex_dc.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_rR_cls
-- name    : GlobalTheory.CompanionTheory.WaveFc.Asm.rR_cls
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:22:40.506719+00:00
-- url     : https://prove2.me/theorems/31dc27a3-78fe-5dbf-a893-1714e873f9a0
-- title:
--   Asm: r R cls
-- statement:
--   The Asm construction uses the r R cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusFirstAssumption.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusFirstAssumption.lean#L80-L82

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveFc GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {μ}

theorem GlobalTheory.CompanionTheory.WaveFc.Asm.rR_cls (hC : ClsFacts) (hO : SobOps) (hL : LgFacts) (hU : Unimod) (hR : RCalc) {f : Mat n → V}
    (hf : Sob μ f) (h : G n) : rR μ V h (cls μ f) = cls μ (fun y => f (y * h.val)) := by sorry
