-- Prove2me | solution 1 for P2M_PositivityTheory_RgBcC__T_f_954f77c489a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:29.296563+00:00
-- url     : https://prove2.me/submissions/124fb813-b9d5-4dc9-af99-3619534e8675

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
import Theorems.hex_4a.hex_a8.Thm_P2M_PositivityTheory_RgBcC_lef__apply_d8c1cd76cc81
import Theorems.hex_fd.hex_7c.Thm_PositivityTheory_RgBcC_lefT_apply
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
namespace PositivityTheory.RgBcC
theorem _root_.solution : lefΓ n lam * lefT n lam = lefT n lam * lefΓ n lam := by
  rw [lefΓ_apply, lefT_apply, cj_mul hu, cj_mul hu, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one,
    one_mul, mul_one]
end PositivityTheory.RgBcC
