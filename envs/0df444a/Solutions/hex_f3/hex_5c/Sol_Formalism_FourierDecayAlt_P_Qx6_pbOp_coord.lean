-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.pbOp_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:41:42.061054+00:00
-- url     : https://prove2.me/submissions/207a53a6-ff18-4349-b0b8-bd9682a9c124

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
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
theorem _root_.solution (l : Fin r) {c : Fin r → ℂ} (hc : c ∈ OmX r) : pbOp l (fun x : Fin r → ℂ => x l) c = 0 := by
  have hd : fderiv ℝ (fun x : Fin r → ℂ => x l) c = ContinuousLinearMap.proj l :=
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin r => ℂ) l c).fderiv
  simp only [pbOp, wirtBar, hc, if_true, hd, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul,
    Complex.I_mul_I]
  ring
end Formalism.FourierDecayAlt.P.Qx6
