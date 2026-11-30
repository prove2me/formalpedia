-- Prove2me | solution 1 for P2M_PositivityTheory_RgBcC____f_87861a0e9047
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:30.864639+00:00
-- url     : https://prove2.me/submissions/e0bf61e2-23bf-4867-b748-ceb9d1ffadb3

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
import Theorems.hex_4a.hex_a8.Thm_P2M_PositivityTheory_RgBcC_lef__apply_d8c1cd76cc81
import Theorems.hex_93.hex_1c.Thm_P2M_PositivityTheory_RgBcC_neg_kron__34926f643573
import Theorems.hex_8c.hex_47.Thm_P2M_PositivityTheory_RgBcC_lef__apply_1a6703e9eee8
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
theorem _root_.solution (H : Mat n) : lefΓ n lam * lefι n lam H = -(lefι n lam H * lefΓ n lam) := by
  have hk : gamM (-1 : Matrix (Md n) (Md n) ℂ) * annL n (cf n H) = -(annL n (cf n H) * gamM (-1 : Matrix (Md n) (Md n) ℂ)) := by
    rw [(hC n (-1) 0 (cf n H)).2, Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mulVec, Matrix.one_mulVec,
      map_neg, mul_neg, neg_neg]
  rw [lefΓ_apply, lefι_apply, cj_mul hu, cj_mul hu, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hk,
    neg_kron', map_neg]
end PositivityTheory.RgBcC
