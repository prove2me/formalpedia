-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.pbOp_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:31:15.510184+00:00
-- url     : https://prove2.me/submissions/389c26b2-e417-4f4f-b101-156502e5fb52

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_b2.Thm_Formalism_FourierDecayAlt_P_Qx6_pbOp_smul
import Theorems.hex_f3.hex_5c.Thm_Formalism_FourierDecayAlt_P_Qx6_pbOp_coord
import Theorems.hex_5d.hex_11.Thm_Formalism_FourierDecayAlt_P_Qx6_pbOp_coordBar
import Theorems.hex_c3.hex_d6.Thm_Formalism_FourierDecayAlt_P_Qx6_diff_gamma
import Theorems.hex_88.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_nu_sq
import Theorems.hex_2e.hex_37.Thm_Formalism_FourierDecayAlt_P_Qx6_nu_ne
import Theorems.hex_f8.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx6_diff_coord
import Theorems.hex_63.hex_1b.Thm_Formalism_FourierDecayAlt_P_Qx6_diff_coordBar
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (l : Fin r) {c : Fin r → ℂ} (hc : c ∈ OmX r) :
    pbOp l (fun x : Fin r → ℂ => ((‖x l‖ ^ 1 : ℝ) : ℂ)) c = (1 / 2 : ℂ) * ((‖c l‖ ^ 1 : ℝ) : ℂ) := by
  have h1 := pbOp_smul l hc (diff_gamma l 1 hc) (diff_gamma l 1 hc)
  have h2 := pbOp_smul l hc (diff_coord l c) (diff_coordBar l c)
  rw [nu_sq, h2, pbOp_coord l hc, pbOp_coordBar l hc] at h1
  have h3 := congrFun (nu_sq l) c
  simp only [smul_eq_mul, zero_mul, add_zero] at h1 h3
  have hne := nu_ne l hc
  rw [← h3] at h1
  apply mul_left_cancel₀ hne
  linear_combination (-1 / 2 : ℂ) * h1
end Formalism.FourierDecayAlt.P.Qx6
