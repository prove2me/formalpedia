-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.pt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:27:58.378124+00:00
-- url     : https://prove2.me/submissions/4105b8e6-4bcb-4e45-bfd7-2722e4f42bc9

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_9b.hex_19.Thm_Formalism_FourierDecayAlt_P_Qx6_mul_mem_of_mem_inv_mul_ideal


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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hW : WeylLevelElementFacts) (l : Fin r) {D : Set (Mx k r)} {c : Fin r → ℂ} (hc : c ∈ OmX r) {x : Mx k r}
    (hx : x ∈ Glev k r l.succ) (hxD : x ∈ Dc1 l D c) : w1 k r l (c l) * x ∈ Glev k r l.castSucc ∩ D :=
  ⟨mul_mem_of_mem_inv_mul_ideal hW l (hc l) hx, hxD⟩
end Formalism.FourierDecayAlt.P.Qx6
