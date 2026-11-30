-- Prove2me | Theorems.hex_47.hex_99.Thm_P2M_PositivityTheory_RgBcC_clm_mul__fb50ba1f2db3
-- name    : P2M_PositivityTheory_RgBcC_clm_mul__fb50ba1f2db3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:15:02.984714+00:00
-- url     : https://prove2.me/theorems/4799440f-084e-5f5a-b523-4de307889b4c
-- title:
--   P2 M Positivity Theory Rg Bc C clm mul  fb50ba1f2db3: P2 M Positivity Theory Rg Bc C clm mul  fb50ba1f2db3
-- statement:
--   The P2 M Positivity Theory Rg Bc C clm mul  fb50ba1f2db3 construction uses the P2 M Positivity Theory Rg Bc C clm mul  fb50ba1f2db3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/FrameZeroApply.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/FrameZeroApply.lean#L18-L18

import Definitions.hex_ce.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigLocal
import Definitions.hex_8c.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_FrameZeroApply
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

theorem P2M_PositivityTheory_RgBcC_clm_mul__fb50ba1f2db3 (A B : Matrix (Ix n lam) (Ix n lam) ℂ) : clm lam (A * B) = clm lam A * clm lam B := by sorry

alias «PositivityTheory».«RgBcC».«clm_mul'» := P2M_PositivityTheory_RgBcC_clm_mul__fb50ba1f2db3
