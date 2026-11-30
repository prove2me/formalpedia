-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Ux1.kap_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T18:14:18.396909+00:00
-- url     : https://prove2.me/submissions/a3890363-1cd4-413d-9d4e-742ec542a889

import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_6a.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleyForm
import Definitions.hex_51.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactlySupportedBanachModel
import Theorems.hex_ab.hex_91.Thm_UpperTheory_Reformulated_B_Qj14_kap_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Ux1
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Ux1
theorem _root_.solution {Y : Mat k r} (hY : inLie k r Y) (hu : IsUnit (1 - Y).det) : kap Y ∈ GV k r := by
  first | exact UpperTheory.Reformulated.B.Qj14.kap_mem .. | (apply UpperTheory.Reformulated.B.Qj14.kap_mem <;> assumption) | (intros; apply UpperTheory.Reformulated.B.Qj14.kap_mem <;> assumption) | (apply @UpperTheory.Reformulated.B.Qj14.kap_mem <;> assumption) | (intros; apply @UpperTheory.Reformulated.B.Qj14.kap_mem <;> assumption) | (apply @UpperTheory.Reformulated.B.Qj14.kap_mem <;> first | assumption | infer_instance) | exact @UpperTheory.Reformulated.B.Qj14.kap_mem k r Y hY hu | exact @UpperTheory.Reformulated.B.Qj14.kap_mem k r Y hY | exact @UpperTheory.Reformulated.B.Qj14.kap_mem k r Y | exact @UpperTheory.Reformulated.B.Qj14.kap_mem k r | exact @UpperTheory.Reformulated.B.Qj14.kap_mem k
end Formalism.FourierDecayAlt.P.Ux1
