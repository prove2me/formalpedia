-- Prove2me | Theorems.hex_35.hex_4a.Thm_P2M_PositivityTheory_RgBcC_T__f_30e20a2b55d1
-- name    : P2M_PositivityTheory_RgBcC_T__f_30e20a2b55d1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:02.434593+00:00
-- url     : https://prove2.me/theorems/354a65cc-f642-5410-9457-56e4b858ae0f
-- title:
--   P2 M Positivity Theory Rg Bc C T  f 30e20a2b55d1: P2 M Positivity Theory Rg Bc C T  f 30e20a2b55d1
-- statement:
--   The P2 M Positivity Theory Rg Bc C T  f 30e20a2b55d1 construction uses the P2 M Positivity Theory Rg Bc C T  f 30e20a2b55d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L102-L104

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

theorem P2M_PositivityTheory_RgBcC_T__f_30e20a2b55d1 (H : Mat n) : lefT n lam * lefε n lam H = lefε n lam H * lefT n lam := by sorry

alias «PositivityTheory».«RgBcC».«Tε_f» := P2M_PositivityTheory_RgBcC_T__f_30e20a2b55d1
