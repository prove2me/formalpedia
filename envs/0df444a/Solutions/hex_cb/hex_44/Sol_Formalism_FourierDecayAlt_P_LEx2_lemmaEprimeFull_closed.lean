-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LEx2.lemmaEprimeFull_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T01:04:08.491811+00:00
-- url     : https://prove2.me/submissions/24b48f59-752d-419c-9914-1b5d27828f60

import Definitions.hex_cf.hex_73.Def_Formalism_HermitianCurvature_StatementLE
import Definitions.hex_8c.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftBound
import Definitions.hex_79.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeOfProdLinearLe
import Definitions.hex_70.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightedL2BoundedMul
import Definitions.hex_61.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cauchy
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Theorems.hex_ce.hex_42.Thm_Formalism_FourierDecayAlt_P_LEx2_lemmaEprimeFull_fromSteps
import Theorems.hex_ee.hex_33.Thm_Formalism_FourierDecayAlt_P_LEx2_derived_energy_L2
import Theorems.hex_2d.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx2_epCoefInt
import Theorems.hex_59.hex_13.Thm_Formalism_FourierDecayAlt_P_LEx2_lemmaEprime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LEx2
open Formalism.FourierDecayAlt.LE
namespace Formalism.FourierDecayAlt.P.LEx2
theorem _root_.solution : LemmaEprimeFull :=
  lemmaEprimeFull_fromSteps derived_energy_L2 epCoefInt lemmaEprime
end Formalism.FourierDecayAlt.P.LEx2
