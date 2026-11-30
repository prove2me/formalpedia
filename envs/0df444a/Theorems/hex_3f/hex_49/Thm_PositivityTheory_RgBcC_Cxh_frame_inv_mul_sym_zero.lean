-- Prove2me | Theorems.hex_3f.hex_49.Thm_PositivityTheory_RgBcC_Cxh_frame_inv_mul_sym_zero
-- name    : PositivityTheory.RgBcC.Cxh.frame_inv_mul_sym_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:21:10.085656+00:00
-- url     : https://prove2.me/theorems/3f498853-fa1e-5b39-8dda-dd95251808a3
-- title:
--   Cxh: frame inv mul sym zero
-- statement:
--   The Cxh construction uses the frame inv mul sym zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KroneckerSmoothness/FrameInvMulSymZero.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KroneckerSmoothness/FrameInvMulSymZero.lean#L17-L31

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

theorem PositivityTheory.RgBcC.Cxh.frame_inv_mul_sym_zero (hu : IsUnit (sqQ lam)) (hG : GamMul) (x : Mat n) :
    lefFr n lam x⁻¹ * lefS n lam 0 =
      cjL lam (gamM (0 : Matrix (Md n) (Md n) ℂ) ⊗ₖ rhoW lam x⁻¹) := by sorry
