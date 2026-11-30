-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_tB_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:54:12.217065+00:00
-- url     : https://prove2.me/submissions/16494b3e-f22b-45ac-b682-81d72fe04683

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_66.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_hat_apply
import Theorems.hex_5c.hex_ff.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_good_QL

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
theorem _root_.solution (ho : IsOpen (UU Dc)) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ) (a b : Fin 2)
    (Ψ : (sfData E L ho).V) {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r} (hg : g ∈ Glev k r L) (hgD : g ∈ Dc c) :
    ((tB E L ho z z' Y a b Ψ : (sfData E L ho).V) : Fn k r E) c g = tL k r z z' L Y a b ((Ψ : Fn k r E) c) g :=
  sf_hat_apply ho (stp_good_QL ho z z' Y a b) Ψ hc hg hgD
end Formalism.FourierDecayAlt.P.Qx6
