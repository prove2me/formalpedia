-- Prove2me | Theorems.hex_30.hex_0c.Thm_P2M_PositivityTheory_RgBcC_lef__apply_266b1b5cce85
-- name    : P2M_PositivityTheory_RgBcC_lef__apply_266b1b5cce85
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:25:35.898042+00:00
-- url     : https://prove2.me/theorems/300c576b-3eac-4997-b223-ff1dbef37895
-- title:
--   P2 M Positivity Theory Rg Bc C lef  apply 266b1b5cce85: P2 M Positivity Theory Rg Bc C lef  apply 266b1b5cce85
-- statement:
--   The P2 M Positivity Theory Rg Bc C lef  apply 266b1b5cce85 construction uses the P2 M Positivity Theory Rg Bc C lef  apply 266b1b5cce85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/FrameZeroApply.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/FrameZeroApply.lean#L35-L35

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

theorem P2M_PositivityTheory_RgBcC_lef__apply_266b1b5cce85 (H : Mat n) : lefε n lam H = cjL lam (creL n (cf n H) ⊗ₖ (1 : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ)) := by sorry

alias «PositivityTheory».«RgBcC».«lefε_apply» := P2M_PositivityTheory_RgBcC_lef__apply_266b1b5cce85
