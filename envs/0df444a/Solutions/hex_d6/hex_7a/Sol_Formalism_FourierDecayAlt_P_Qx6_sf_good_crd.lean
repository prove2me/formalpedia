-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.sf_good_crd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:05:21.244418+00:00
-- url     : https://prove2.me/submissions/36e905e5-0b03-454e-9ec9-0bb4e7d5cf8e

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f8.hex_f9.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_good_of
import Theorems.hex_30.hex_9a.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_diff
import Theorems.hex_3e.hex_ef.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_opL
import Theorems.hex_a6.hex_01.Thm_Formalism_FourierDecayAlt_P_Qx6_near_pt
import Theorems.hex_2e.hex_fe.Thm_Formalism_FourierDecayAlt_P_Qx6_opL_germ
import Theorems.hex_11.hex_f9.Thm_Formalism_FourierDecayAlt_P_Qx6_opL_lin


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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (ho : IsOpen (UU Dc)) (a : Fin r) (q : Fin 6) : (sfData E L ho).Good (crd (opL a q)) :=
  sf_good_of ho (fun _ h => Qx3.sf_opL (fun _ hx => hx.1) a q h)
    (fun Φ Ψ _ _ he c hc g hg hgD => by
      apply opL_germ
      filter_upwards [near_pt ho hc hgD] with c' hc'
      exact he c' hc'.1 g hg hc'.2)
    (fun _ _ h h' s _ hc _ hg hgD => opL_lin a q s (sf_diff h hc hg hgD) (sf_diff h' hc hg hgD))
end Formalism.FourierDecayAlt.P.Qx6
