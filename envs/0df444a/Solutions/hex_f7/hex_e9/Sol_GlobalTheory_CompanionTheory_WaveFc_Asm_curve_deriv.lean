-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveFc.Asm.curve_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:42.262224+00:00
-- url     : https://prove2.me/submissions/4a2e8e7f-4c2e-4d66-bd84-3a3bb000f3dd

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
variable [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {Ω : Msob μ V →ₗ[ℂ] Msob μ V} {T : Lp V 2 μ →L[ℂ] Lp V 2 μ}
namespace GlobalTheory.CompanionTheory.WaveFc.Asm
theorem _root_.solution (hFc : Fcurve) (F : FCalc (Lp V 2 μ) (Msob μ V) Ω T) (c : ℝ) {N j : ℕ} (hj : j + 2 ≤ 4 * N) (t : ℝ)
    (x : Lp V 2 μ) :
    HasDerivAt (fun s => F.Φ (toC0 (wv c N j s)) x) (F.Φ (toC0 (wv c N (j + 1) t)) x) t := by
  have h := (hFc c N j hj t).2
  let L : C₀(ℝ, ℂ) →L[ℂ] Lp V 2 μ := (ContinuousLinearMap.apply ℂ (Lp V 2 μ) x).comp F.Φ
  exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
end GlobalTheory.CompanionTheory.WaveFc.Asm
