-- Prove2me | Theorems.hex_18.hex_a4.Thm_PositivityTheory_RgBcC_Cxh_clm_entry
-- name    : PositivityTheory.RgBcC.Cxh.clm_entry
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:21:05.329986+00:00
-- url     : https://prove2.me/theorems/18a40f4d-8a2d-51f1-bb2d-257e847ec260
-- title:
--   Cxh: clm entry
-- statement:
--   The Cxh construction uses the clm entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KroneckerSmoothness/FrameInvMulSymZero.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KroneckerSmoothness/FrameInvMulSymZero.lean#L33-L40

import Definitions.hex_fd.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigOf
import Definitions.hex_ff.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnChartInv
import Definitions.hex_34.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_KroneckerSmoothness_FrameInvMulSymZero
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
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxh
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {lam : Fin n → ℤ}

theorem PositivityTheory.RgBcC.Cxh.clm_entry (M : Matrix (Ix n lam) (Ix n lam) ℂ) (u : EV n lam) (r : Ix n lam) :
    (clm lam M u) r = ∑ c, M r c * u c := by sorry
