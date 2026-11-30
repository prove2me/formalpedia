-- Prove2me | solution 1 for P2M_PositivityTheory_RgBcC_S__f_9ed3d31dd31b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:15:45.347827+00:00
-- url     : https://prove2.me/submissions/5d07c595-4705-481f-8f02-838e6758e1c8

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
import Theorems.hex_15.hex_a5.Thm_PositivityTheory_RgBcC_lefS_apply
import Theorems.hex_d2.hex_75.Thm_P2M_PositivityTheory_RgBcC_smul_one_mulVec__247af69eba91
import Theorems.hex_30.hex_0c.Thm_P2M_PositivityTheory_RgBcC_lef__apply_266b1b5cce85
import Theorems.hex_70.hex_03.Thm_PositivityTheory_RgBcC_cj_mul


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
open scoped Kronecker ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
variable {n : ℕ} {lam : Fin n → ℤ}
variable (hu : IsUnit (sqQ lam)) (hG : GamMul) (hC : GamCre)
include hu hG
include hC
namespace PositivityTheory.RgBcC
theorem _root_.solution (s : ℝ) (H : Mat n) : lefS n lam s * lefε n lam H = (s : ℂ) • (lefε n lam H * lefS n lam s) := by
  rw [lefS_apply, lefε_apply, cj_mul hu, cj_mul hu, ← mul_kronecker_mul, ← mul_kronecker_mul, (hC n _ _ 0).1,
    smul_one_mulVec', map_smul, smul_mul_assoc, smul_kronecker, map_smul]
end PositivityTheory.RgBcC
