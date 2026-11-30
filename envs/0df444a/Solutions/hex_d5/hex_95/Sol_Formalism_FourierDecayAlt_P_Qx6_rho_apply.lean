-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.rho_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:23:14.241594+00:00
-- url     : https://prove2.me/submissions/e4cb4d73-abe8-459b-aacc-685dba809bec

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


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
theorem _root_.solution (hW : WeylLevelElementFacts) (l : Fin r) {D : Set (Mx k r)} (hD : IsOpen D) (F : (levData E l.castSucc hD).V)
    {c : Fin r → ℂ} (hc : c ∈ OmX r) {x : Mx k r} (hx : x ∈ Glev k r l.succ) (hxD : x ∈ Dc1 l D c) :
    ((rho E hW l hD F : (sfData E l.succ (ho1 l hD)).V) : Fn k r E) c x = (F : Mx k r → E) (w1 k r l (c l) * x) :=
  cutP_on _ hc hx hxD
end Formalism.FourierDecayAlt.P.Qx6
