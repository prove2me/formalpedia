-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.HatData.hat_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:29:49.44132+00:00
-- url     : https://prove2.me/submissions/c0f1e329-948b-4626-acc2-815876dca448

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_c7.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.Qx6.HatData
variable {X : Type*} [AddCommGroup X] [Module ℂ X] {H : HatData X}
namespace Formalism.FourierDecayAlt.P.Qx6.HatData
theorem _root_.solution {T S : X → X} (hT : H.Good T) (hS : H.Good S) (h : ∀ x ∈ H.G, H.N (T x) = H.N (S x)) :
    H.hat T = H.hat S := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [hat_apply hT, hat_apply hS]
  exact h _ v.2.1
end Formalism.FourierDecayAlt.P.Qx6.HatData
