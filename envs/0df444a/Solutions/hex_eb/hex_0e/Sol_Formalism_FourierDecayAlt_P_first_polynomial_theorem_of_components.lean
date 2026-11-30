-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.first_polynomial_theorem_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:02:41.681848+00:00
-- url     : https://prove2.me/submissions/4a08f3e1-50cb-4281-9e62-f5182b6a8175

import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Definitions.hex_3d.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialTheoremCorollary
import Theorems.hex_b0.hex_c4.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_first_polynomial_theorem_of_parts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.FormPairingAction.PlaneWaveTheoremOfParts :=
  Formalism.FourierDecayAlt.P.WordNormLpLemmas.first_polynomial_theorem_of_parts
end Formalism.FourierDecayAlt.P
