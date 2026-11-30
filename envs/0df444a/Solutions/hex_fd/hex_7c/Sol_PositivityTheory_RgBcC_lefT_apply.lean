-- Prove2me | solution 1 for PositivityTheory.RgBcC.lefT_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:37:13.453058+00:00
-- url     : https://prove2.me/submissions/52c8cb38-fd52-48d8-bd4e-275238fe4cba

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
theorem _root_.solution : lefT n lam = cjL lam ((1 : Matrix (Finset (Md n)) (Finset (Md n)) ℂ) ⊗ₖ swapJ lam) := rfl
end PositivityTheory.RgBcC
