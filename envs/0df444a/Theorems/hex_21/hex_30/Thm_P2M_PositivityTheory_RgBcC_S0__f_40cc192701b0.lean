-- Prove2me | Theorems.hex_21.hex_30.Thm_P2M_PositivityTheory_RgBcC_S0__f_40cc192701b0
-- name    : P2M_PositivityTheory_RgBcC_S0__f_40cc192701b0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:23.450726+00:00
-- url     : https://prove2.me/theorems/21300982-a9a2-5443-8a07-05cd6f6b3ddd
-- title:
--   P2 M Positivity Theory Rg Bc C S0  f 40cc192701b0: P2 M Positivity Theory Rg Bc C S0  f 40cc192701b0
-- statement:
--   The P2 M Positivity Theory Rg Bc C S0  f 40cc192701b0 construction uses the P2 M Positivity Theory Rg Bc C S0  f 40cc192701b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L128-L133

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

theorem P2M_PositivityTheory_RgBcC_S0__f_40cc192701b0 (hG : GamMul) (x : Mat n) (hx : x ∈ GLs n) :
    lefT n lam * lefFr n lam (xᴴ⁻¹) * lefS n lam 0 = lefFr n lam x * lefT n lam * lefS n lam 0 := by sorry

alias «PositivityTheory».«RgBcC».«S0θ_f» := P2M_PositivityTheory_RgBcC_S0__f_40cc192701b0
