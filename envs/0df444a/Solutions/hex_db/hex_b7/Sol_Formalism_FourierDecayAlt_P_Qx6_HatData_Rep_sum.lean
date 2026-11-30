-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.HatData.Rep.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:51:16.036305+00:00
-- url     : https://prove2.me/submissions/b35bfa91-cf3a-4103-afbd-377d1f08f3ce

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_bb.hex_20.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_good_sum
import Theorems.hex_01.hex_ac.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_sum
import Theorems.hex_db.hex_b6.Thm_Formalism_FourierDecayAlt_P_Qx2_good_sum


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
namespace Rep
theorem _root_.solution {ι : Type*} (s : Finset ι) {T : ι → X → X} {b : ι → Module.End ℂ H.V}
    (h : ∀ j ∈ s, Rep H (T j) (b j)) : Rep H (fun x => ∑ j ∈ s, T j x) (∑ j ∈ s, b j) := by
  have hg : ∀ j ∈ s, H.Good (T j) := fun j hj => (h j hj).1
  refine And.intro (good_sum s hg) ?_
  rw [hat_sum s hg]
  exact Finset.sum_congr rfl (fun j hj => (h j hj).2)
end Rep
end Formalism.FourierDecayAlt.P.Qx6.HatData
