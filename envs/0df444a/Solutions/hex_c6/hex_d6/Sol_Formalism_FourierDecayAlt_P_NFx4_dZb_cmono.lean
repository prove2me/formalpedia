-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.dZb_cmono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:54:09.713863+00:00
-- url     : https://prove2.me/submissions/0c9b92b3-f935-4e41-bd41-0c5a662033e1

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_40.hex_b8.Thm_Formalism_FourierDecayAlt_P_NFx4_dZ_dZb_of
import Theorems.hex_36.hex_06.Thm_Formalism_FourierDecayAlt_P_NFx4_fderiv_cmono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {U : Set ℂ}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (ζ0 c : ℂ) (j l : ℕ) :
    dZb (fun x => c * mono ζ0 j l x) = fun w => (c * l) * mono ζ0 j (l - 1) w := by
  funext w
  rw [(dZ_dZb_of (fderiv_cmono ζ0 c j l w)).2]
end Formalism.FourierDecayAlt.P.NFx4
