-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.polynomial_map_proper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:20:53.788331+00:00
-- url     : https://prove2.me/submissions/1982acf5-234d-45a6-9e35-6c8c5b113541

import Definitions.hex_6f.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_PolyProperOfMx
import Definitions.hex_48.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_MXMulVecMid
import Definitions.hex_36.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialMapProper
import Theorems.hex_58.hex_ce.Thm_PI_PolynomialProperness_mxFacts
import Theorems.hex_12.hex_08.Thm_PI_PolynomialProperness_polyProper_of_mx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C2.PolyProper :=
  PI.PolynomialProperness.polyProper_of_mx PI.PolynomialProperness.mxFacts
end Formalism.FourierDecayAlt.P
