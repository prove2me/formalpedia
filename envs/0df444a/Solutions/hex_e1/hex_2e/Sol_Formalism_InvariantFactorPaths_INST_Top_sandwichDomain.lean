-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.INST.Top.sandwichDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:46:47.838939+00:00
-- url     : https://prove2.me/submissions/44d49409-53b2-499e-bf88-4dc52972a9c9

import Definitions.hex_35.hex_56.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_GlFirstLineDividedPowers
import Definitions.hex_c9.hex_95.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_SwappedHighestWeightNeZero
import Definitions.hex_32.hex_58.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Spread
import Definitions.hex_07.hex_6f.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Descent
import Definitions.hex_60.hex_05.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Ascent
import Definitions.hex_aa.hex_1d.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Assemble
import Definitions.hex_f1.hex_66.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_FinalW
import Theorems.hex_f9.hex_a1.Thm_Formalism_InvariantFactorPaths_INST_Top_ascentDomain
import Theorems.hex_dd.hex_b2.Thm_Formalism_InvariantFactorPaths_INST_Top_sandwichZ
import Theorems.hex_79.hex_14.Thm_Formalism_InvariantFactorPaths_INST_sandwichDomain_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.INST Formalism.InvariantFactorPaths.INST.Top
namespace Formalism.InvariantFactorPaths.INST.Top
theorem _root_.solution : SandwichDomain := sandwichDomain_of sandwichZ ascentDomain
end Formalism.InvariantFactorPaths.INST.Top
