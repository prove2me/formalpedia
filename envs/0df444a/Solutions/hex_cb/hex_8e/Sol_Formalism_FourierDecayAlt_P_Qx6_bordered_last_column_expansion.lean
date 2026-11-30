-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.bordered_last_column_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:46.138135+00:00
-- url     : https://prove2.me/submissions/782cea2f-e547-40fa-96ba-6b38f97212e3

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_da.hex_69.Thm_Formalism_FourierDecayAlt_P_Qx6_capelli_block00_eq_full_minor
import Theorems.hex_4a.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_uC_succ
import Theorems.hex_28.hex_30.Thm_Formalism_FourierDecayAlt_P_Qx6_signed_expansion_last_row_entry10
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
local notation "ho" => ho1 l hD
local notation "tt" => tB E l.succ (ho1 l hD) z z' Y
local notation "Ci" => mulB E l.succ (ho1 l hD) (aCi k l)
local notation "Cbi" => mulB E l.succ (ho1 l hD) (aCbi k l)
local notation "uu" => uC k r l.castSucc Y
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution : borderedMinorLastColumn E l hD z z' (uu - 1) =
    bTss E l hD (uu - (mdim k r l.succ : ℂ) - 1) * tt 0 0 + Cbi * tt 1 0 := by
  have h := signed_expansion_last_row_entry10 (E := E) hD z z' Y Cbi 1
  simp only [mul_one] at h
  unfold borderedMinorLastColumn scaledColumnVectorOperator
  rw [h, capelli_block00_eq_full_minor, sub_right_comm uu 1, stp_uC_succ, sub_neg_eq_add]
end Formalism.FourierDecayAlt.P.Qx6
