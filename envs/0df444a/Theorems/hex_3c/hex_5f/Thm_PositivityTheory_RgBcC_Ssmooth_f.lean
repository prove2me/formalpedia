-- Prove2me | Theorems.hex_3c.hex_5f.Thm_PositivityTheory_RgBcC_Ssmooth_f
-- name    : PositivityTheory.RgBcC.Ssmooth_f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:28:40.683693+00:00
-- url     : https://prove2.me/theorems/3c5f88ee-59fc-5803-9fc3-ba22bdd6fb07
-- title:
--   Rg Bc C: Ssmooth f
-- statement:
--   The Rg Bc C construction uses the Ssmooth f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KronConjTranspose.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KronConjTranspose.lean#L59-L68

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {lam : Fin n → ℤ}

theorem PositivityTheory.RgBcC.Ssmooth_f (hScal : GamScal) : ContDiff ℝ ∞ (lefS n lam) := by sorry
