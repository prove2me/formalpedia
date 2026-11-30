-- Prove2me | Theorems.hex_21.hex_eb.Thm_P2M_PositivityTheory_RgBcC_T__f_7c54902c2466
-- name    : P2M_PositivityTheory_RgBcC_T__f_7c54902c2466
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:06.145873+00:00
-- url     : https://prove2.me/theorems/21eb06e8-f628-5a6b-b1ae-244d01960000
-- title:
--   P2 M Positivity Theory Rg Bc C T  f 7c54902c2466: P2 M Positivity Theory Rg Bc C T  f 7c54902c2466
-- statement:
--   The P2 M Positivity Theory Rg Bc C T  f 7c54902c2466 construction uses the P2 M Positivity Theory Rg Bc C T  f 7c54902c2466 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L106-L108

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
variable (hu : IsUnit (sqQ lam)) (hS : SwapLaws)
include hu hS

theorem P2M_PositivityTheory_RgBcC_T__f_7c54902c2466 (H : Mat n) : lefT n lam * lefι n lam H = lefι n lam H * lefT n lam := by sorry

alias «PositivityTheory».«RgBcC».«Tι_f» := P2M_PositivityTheory_RgBcC_T__f_7c54902c2466
