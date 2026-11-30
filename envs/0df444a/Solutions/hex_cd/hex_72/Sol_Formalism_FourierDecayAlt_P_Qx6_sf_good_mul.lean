-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.sf_good_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:05:46.254396+00:00
-- url     : https://prove2.me/submissions/f55ecfbf-d755-459f-80fe-2ec0a9e4552e

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_f8.hex_f9.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_good_of
import Theorems.hex_89.hex_69.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_smul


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
theorem _root_.solution (ho : IsOpen (UU Dc)) {a : Fn k r ℂ} (ha : SmoothFam k r L (UU Dc) a) :
    (sfData E L ho).Good (mulF a) :=
  sf_good_of ho (fun _ h => Qx3.sf_smul ha h)
    (fun Φ Ψ _ _ he c hc g hg hgD => by
      show a c g • Φ c g = a c g • Ψ c g
      rw [he c hc g hg hgD])
    (fun Φ Ψ _ _ s c _ g _ _ => by
      show a c g • (Φ c g + s • Ψ c g) = a c g • Φ c g + s • (a c g • Ψ c g)
      rw [smul_add, smul_comm])
end Formalism.FourierDecayAlt.P.Qx6
