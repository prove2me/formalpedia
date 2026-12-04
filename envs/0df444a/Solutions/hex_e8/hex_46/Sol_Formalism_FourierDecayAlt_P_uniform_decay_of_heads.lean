-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.uniform_decay_of_heads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:16:16.020999+00:00
-- url     : https://prove2.me/submissions/572fb235-bb1d-4b5a-8468-978a61211768

import Definitions.hex_46.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormFsvSubOnePow
import Definitions.hex_b2.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDifferenceForm
import Definitions.hex_3c.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UniformDecayOfParts
import Theorems.hex_3e.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBO_decayUnifOfHeads

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PBO.DecayUnifOfHeads := Formalism.FourierDecayAlt.P.PBO.decayUnifOfHeads
end Formalism.FourierDecayAlt.P
