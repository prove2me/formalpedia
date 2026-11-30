-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.isBorder0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:25:58.625835+00:00
-- url     : https://prove2.me/submissions/5c11b948-0d2a-49dd-a3ac-69cf494e72f5

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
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
variable (k) {r : ℕ} (l : Fin r)
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution : IsBorder (e0 k l) (es0 k l) (v0 k l) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  · intro a b h
    have h' := congrArg Fin.val h
    simp only [v0] at h'
    exact Fin.ext (by omega)
  · intro h
    have h' := congrArg Fin.val h
    (simp only [e0, es0] at h') <;> omega
  · intro j h
    have h' := congrArg Fin.val h
    (simp only [v0, e0] at h') <;> omega
  · intro j h
    have h' := congrArg Fin.val h
    have hj := j.isLt
    (simp only [v0, es0] at h') <;> omega
end Formalism.FourierDecayAlt.P.Qx6
