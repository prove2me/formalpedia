-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.Orb.orbProper_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:33:00.314134+00:00
-- url     : https://prove2.me/submissions/b6b23c03-feb5-4f87-94ba-6f53e0afde82

import Definitions.hex_bf.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubiniOf
import Definitions.hex_29.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_OrbProper
import Definitions.hex_fe.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubiniHolds
import Theorems.hex_4a.hex_24.Thm_UpperTheory_ConvolutionTheory_Loc_orbProper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Tf UpperTheory.V.Z.Tf.Orb
namespace UpperTheory.V.Z.Tf.Orb
theorem _root_.solution : OrbProper := UpperTheory.ConvolutionTheory.Loc.orbProper
end UpperTheory.V.Z.Tf.Orb
