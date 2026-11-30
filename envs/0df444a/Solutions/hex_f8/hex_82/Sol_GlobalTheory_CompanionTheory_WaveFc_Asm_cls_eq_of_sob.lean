-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveFc.Asm.cls_eq_of_sob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:24:20.523042+00:00
-- url     : https://prove2.me/submissions/c037f7cf-0934-4e7a-9289-8744d8a3e7f8

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
import Theorems.hex_66.hex_e1.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_sob_memLp
import Theorems.hex_a3.hex_1b.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_sob_cont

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
namespace GlobalTheory.CompanionTheory.WaveFc.Asm
theorem _root_.solution (hC : ClsFacts) (hU : Unimod) {f f' : Mat n → V} (hf : Sob μ f) (hf' : Sob μ f')
    (h : cls μ f = cls μ f') : ∀ g ∈ GLs n, f g = f' g :=
  (hC n μ V hU).1 f f' (sob_cont hf) (sob_cont hf') (sob_memLp hf) (sob_memLp hf') h
end GlobalTheory.CompanionTheory.WaveFc.Asm
