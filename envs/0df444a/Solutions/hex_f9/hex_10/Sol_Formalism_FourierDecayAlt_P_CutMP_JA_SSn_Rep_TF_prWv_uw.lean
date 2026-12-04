-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.prWv_uw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:06.210435+00:00
-- url     : https://prove2.me/submissions/b8970317-3cb2-4752-8377-e0c940e8501a

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_27.hex_dd.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_proj_frame
import Theorems.hex_7d.hex_b9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_frame_uw
import Theorems.hex_66.hex_03.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_frame_exists
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_93.hex_5b.Thm_Formalism_FourierDecayAlt_P_Qx2_herm_uh
import Theorems.hex_9e.hex_ef.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_exists
import Theorems.hex_8f.hex_77.Thm_Formalism_FourierDecayAlt_Q_TInvW_herm_uh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z) {h : B.Mat k r}
    (hh : h ∈ UWset k r z) (y : Fin (2 * r + k + 1) → ℂ) :
    SSn.prWv k r z (h *ᵥ y) = h *ᵥ SSn.prWv k r z y := by
  obtain ⟨F, hF⟩ := P.Qx8.frame_exists hz hT
  rw [← proj_frame hz hT (frame_uw hh hF), ← proj_frame hz hT hF, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [P.Qx2.herm_uh hh.1, Matrix.mulVec_smul]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
