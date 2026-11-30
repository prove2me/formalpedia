-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.sf_aC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:22:20.53505+00:00
-- url     : https://prove2.me/submissions/ae1a2301-3e38-41d3-b073-67e6ce8fff62

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_9b.hex_ca.Thm_Formalism_FourierDecayAlt_P_Qx3_cd_coord
import Theorems.hex_c5.hex_55.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_ofC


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
variable {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (l : Fin r) : SmoothFam k r L (UU Dc) (aC k l) :=
  Qx3.sf_ofC (Qx3.cd_coord l).contDiffOn (fun _ hx => hx.1)
end Formalism.FourierDecayAlt.P.Qx6
