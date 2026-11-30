-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveLoc.cutAt_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:17:49.346412+00:00
-- url     : https://prove2.me/submissions/6694f438-62ee-49b9-8cbd-96e31ce3bf5c

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_55.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivTwoSmul
import Definitions.hex_fa.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelLocalization
import Theorems.hex_7a.hex_3c.Thm_GlobalTheory_CompanionTheory_WaveLoc_mul_mem
import Theorems.hex_df.hex_f4.Thm_GlobalTheory_CompanionTheory_WaveLoc_inv_mem
import Theorems.hex_b4.hex_25.Thm_GlobalTheory_CompanionTheory_WaveLoc_step_contDiff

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
open scoped ContDiff ZeroAtInfty InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveLoc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveLoc
theorem _root_.solution (hL : LgFacts) (r : ℝ) {x : Mat n} (hx : x ∈ GLs n) :
    ContDiffOn ℝ ∞ (cutAt r x) (GLs n) := by
  have hm : ContDiff ℝ ∞ (fun y : Mat n => x⁻¹ * y) :=
    (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ x⁻¹)).contDiff
  have h1 : ContDiffOn ℝ ∞ (fun y : Mat n => lg (x⁻¹ * y)) (GLs n) :=
    (hL n).2.2.2.1.comp hm.contDiffOn fun _ hy => mul_mem (inv_mem hx) hy
  exact (step_contDiff r).comp_contDiffOn h1
end GlobalTheory.CompanionTheory.WaveLoc
