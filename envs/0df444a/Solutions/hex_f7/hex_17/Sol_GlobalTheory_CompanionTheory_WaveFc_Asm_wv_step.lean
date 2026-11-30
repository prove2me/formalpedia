-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveFc.Asm.wv_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:57.209644+00:00
-- url     : https://prove2.me/submissions/8fb14a47-9f84-4619-86fa-96140f3a18ab

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
import Theorems.hex_21.hex_3f.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_coe_toC0
import Theorems.hex_89.hex_88.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_resolvent_function_vanishes_at_infinity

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
theorem _root_.solution (hW : WvAlg) (F : FCalc (Lp V 2 μ) (Msob μ V) Ω T) {c : ℝ} {N j : ℕ} {t : ℝ}
    (h1 : Continuous (wv c N j t) ∧ Tendsto (wv c N j t) (cocompact ℝ) (𝓝 0))
    (h2 : Continuous (wv c (N + 1) j t) ∧ Tendsto (wv c (N + 1) j t) (cocompact ℝ) (𝓝 0)) :
    F.Φ (toC0 (wv c (N + 1) j t)) = F.Φ (toC0 (wv c N j t)) * T := by
  have e : toC0 (wv c (N + 1) j t) = toC0 (wv c N j t) * toC0 rf := by
    ext y
    rw [ZeroAtInftyContinuousMap.coe_mul, Pi.mul_apply, coe_toC0 h1, coe_toC0 h2, coe_toC0 resolvent_function_vanishes_at_infinity,
      (hW c N t y).2.2.2 j, rf, mul_comm]
  rw [e, F.map_mul, F.res (toC0 rf) (fun y => by rw [coe_toC0 resolvent_function_vanishes_at_infinity]; rfl)]
end GlobalTheory.CompanionTheory.WaveFc.Asm
