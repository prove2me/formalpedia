-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelLevi.fderiv_of_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:40:35.494708+00:00
-- url     : https://prove2.me/submissions/39eed71c-33d5-4e83-8a21-648f1f287626

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
import Theorems.hex_2a.hex_1c.Thm_GlobalTheory_CompanionTheory_RCalc_fderiv_comp_clm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace GlobalTheory.CompanionTheory.GelLevi
theorem _root_.solution (A : E →L[ℝ] E) {x : E → F} {g : E} (hd : DifferentiableAt ℝ x (A g))
    (e : (fun y => x (A y)) =ᶠ[nhds g] x) (v : E) : fderiv ℝ x g v = fderiv ℝ x (A g) (A v) := by
  rw [← e.fderiv_eq (𝕜 := ℝ)]
  exact RCalc.fderiv_comp_clm A hd v
end GlobalTheory.CompanionTheory.GelLevi
