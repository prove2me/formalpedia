-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.int_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:21:11.409849+00:00
-- url     : https://prove2.me/submissions/58564947-eaf1-418f-850b-58f15c6772cf

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_66.hex_13.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_ext
import Theorems.hex_d5.hex_95.Thm_Formalism_FourierDecayAlt_P_Qx6_rho_apply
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hW : WeylLevelElementFacts) (hD : IsDom k r z z' l.castSucc D)
    {T : Module.End ℂ (levData E l.castSucc hD.1).V} {T' : Module.End ℂ (sfData E l.succ (ho1 l hD.1)).V}
    (h1 : T ∈ keepAlg (VLeft z l.castSucc hD.1))
    (h2 : ∀ F ∈ VLeft z l.castSucc hD.1, ∀ c ∈ OmX r, ∀ x ∈ Glev k r l.succ, x ∈ Dc1 l D c →
      ((T F : (levData E l.castSucc hD.1).V) : Mx k r → E) (w1 k r l (c l) * x) =
        ((T' (rho E hW l hD.1 F) : (sfData E l.succ (ho1 l hD.1)).V) : Fn k r E) c x) :
    IntQ (rho E hW l hD.1) (VLeft z l.castSucc hD.1) T T' :=
  ⟨h1, fun F hF => sf_ext _ (fun c hc x hx hxD => by
    rw [rho_apply hW l hD.1 _ hc hx hxD]
    exact h2 F hF c hc x hx hxD)⟩
end Formalism.FourierDecayAlt.P.Qx6
