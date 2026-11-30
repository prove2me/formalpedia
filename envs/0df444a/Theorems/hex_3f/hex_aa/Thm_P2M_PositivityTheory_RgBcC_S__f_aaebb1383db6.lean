-- Prove2me | Theorems.hex_3f.hex_aa.Thm_P2M_PositivityTheory_RgBcC_S__f_aaebb1383db6
-- name    : P2M_PositivityTheory_RgBcC_S__f_aaebb1383db6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:40:05.717712+00:00
-- url     : https://prove2.me/theorems/3faa28fe-bf20-56b5-b4fc-fbbe8c8bc4c6
-- title:
--   P2 M Positivity Theory Rg Bc C S  f aaebb1383db6: P2 M Positivity Theory Rg Bc C S  f aaebb1383db6
-- statement:
--   The P2 M Positivity Theory Rg Bc C S  f aaebb1383db6 construction uses the P2 M Positivity Theory Rg Bc C S  f aaebb1383db6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L74-L76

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
variable (hu : IsUnit (sqQ lam)) (hG : GamMul) (hC : GamCre)
include hu hG

theorem P2M_PositivityTheory_RgBcC_S__f_aaebb1383db6 (s : ℝ) : lefΓ n lam * lefS n lam s = lefS n lam s * lefΓ n lam := by sorry

alias «PositivityTheory».«RgBcC».«SΓ_f» := P2M_PositivityTheory_RgBcC_S__f_aaebb1383db6
