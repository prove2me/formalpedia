-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.MC.Top.theoremMV7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:18:15.538102+00:00
-- url     : https://prove2.me/submissions/e1a6c166-080a-41a1-9d09-79af331e8d93

import Definitions.hex_e4.hex_6d.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_TheoremMCKap7
import Definitions.hex_ab.hex_c4.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_GramHypothesisOfLogBound
import Definitions.hex_fc.hex_64.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_StatementB
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Theorems.hex_de.hex_af.Thm_Formalism_InvariantFactorPaths_MC_theoremMV7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.MC Formalism.InvariantFactorPaths.MC.Top
namespace Formalism.InvariantFactorPaths.MC.Top
theorem _root_.solution : Formalism.CountingSumsFrames.TheoremMV7 := Formalism.InvariantFactorPaths.MC.theoremMV7
end Formalism.InvariantFactorPaths.MC.Top
