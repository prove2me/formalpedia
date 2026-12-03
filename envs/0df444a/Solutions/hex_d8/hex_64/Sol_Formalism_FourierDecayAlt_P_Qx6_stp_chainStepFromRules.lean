-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_chainStepFromRules
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:00:09.347179+00:00
-- url     : https://prove2.me/submissions/39721fb2-dd2e-4357-941a-78d6b43b0f08

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_dd.hex_26.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_chainStepRaw
import Theorems.hex_05.hex_7c.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_chainStep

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
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution : ChainStepFromRules := fun hE hS hB gl ep q rr rl rt w =>
  ⟨stp_chainStepRaw ⟨gl, ep, q, rr, rl, rt, w⟩ hB, stp_chainStep ⟨gl, ep, q, rr, rl, rt, w⟩ hE hS hB⟩
end Formalism.FourierDecayAlt.P.Qx6
