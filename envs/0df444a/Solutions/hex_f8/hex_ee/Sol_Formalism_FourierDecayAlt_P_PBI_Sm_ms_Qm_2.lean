-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.ms_Qm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:51:06.068153+00:00
-- url     : https://prove2.me/submissions/fad475c8-aa68-47a8-88f2-3db05db0351a

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_2c.hex_c1.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_conj
import Theorems.hex_24.hex_49.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_ofReal
import Theorems.hex_fc.hex_cf.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_div
import Theorems.hex_53.hex_36.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_det_ne_of_gPoly
import Theorems.hex_2a.hex_8a.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_nk_pos_of_det
import Theorems.hex_70.hex_5e.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_kap
import Theorems.hex_3c.hex_b1.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_nk
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {r : ℕ} (T T' : ℝ)
variable (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T') (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution : MS (fun Z : G.Mat (r + 1) => Qm (Matrix.of Z)) Z0 := fun i j => by
  have hnk : ((nk (Matrix.of Z0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (nk_pos_of_det (det_ne_of_gPoly T T' hT hT' hU)).ne'
  simp only [Qm, Matrix.of_apply]
  exact cd_div ((cd_kap T T' Z0 hT hT' hU i).mul (cd_conj (cd_kap T T' Z0 hT hT' hU j)))
    (cd_ofReal (cd_nk T T' Z0 hT hT' hU)) hnk
end Formalism.FourierDecayAlt.P.PBI.Sm
