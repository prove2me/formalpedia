-- Prove2me | solution 3 for PositivityTheory.RgBcC.CxbDer.Phi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:51.911523+00:00
-- url     : https://prove2.me/submissions/8d5bc976-3eb8-495d-98df-4d0d2e253aa5

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_5f.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_SumSingleSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxbDer
open PositivityTheory.RgBcC
variable {n : ℕ}
theorem solution (u : Md n → ℂ) (c : Finset (Md n) → ℂ) :
    Phi n u c = (fb n).equivFun (ExteriorAlgebra.ι ℂ u * (fb n).equivFun.symm c) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Phi; try unfold equivFun; try unfold ExteriorAlgebra; first | rfl | simp_all | ring | omega | grind | aesop)
