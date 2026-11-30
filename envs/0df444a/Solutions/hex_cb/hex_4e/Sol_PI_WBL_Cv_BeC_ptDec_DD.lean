-- Prove2me | solution 1 for PI.WBL.Cv.BeC.ptDec_DD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:15:15.638607+00:00
-- url     : https://prove2.me/submissions/db7fdcfe-16e6-4e32-a2c3-72e5dea8a3db

import Definitions.hex_da.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PsiMulStar
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Theorems.hex_2e.hex_39.Thm_PI_WBL_Cv_BeC_ptB_trans
import Theorems.hex_73.hex_3a.Thm_PI_WBL_Cv_BeC_ptB_zero
import Theorems.hex_1d.hex_02.Thm_PI_WBL_Cv_BeC_ptB_add
import Theorems.hex_ba.hex_82.Thm_PI_WBL_Cv_BeC_ptB_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv PI.WBL.Cv.BeC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv.BeC
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {σ : Mx k r → (H →L[ℂ] H)} {a : ℝ} (hG : GrpF k r z)
    (hσ : SigU σ) (ha : 1 ≤ a) {w0 : H} (h0 : PtB σ a w0) :
    PtDec σ a (fun v => v ∈ Formalism.MainNotions.BridgeLemma₄.DDsp σ w0) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ptB_trans hG hσ ha h0 hy
  | zero => exact ptB_zero σ a
  | add x y _ _ hx hy => exact ptB_add hx hy
  | smul c x _ hx => exact ptB_smul c hx
end PI.WBL.Cv.BeC
