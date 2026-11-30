-- Prove2me | solution 1 for P2M_PositivityTheory_RgBcC_smul_one_mulVec__247af69eba91
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:43.470073+00:00
-- url     : https://prove2.me/submissions/8d72b065-88eb-4a43-84be-725b101fd328

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix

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
namespace PositivityTheory.RgBcC
theorem _root_.solution {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁] (s : ℂ) (v : ι₁ → ℂ) :
    (s • (1 : Matrix ι₁ ι₁ ℂ)) *ᵥ v = s • v := by
  rw [Matrix.smul_mulVec, one_mulVec]
end PositivityTheory.RgBcC
