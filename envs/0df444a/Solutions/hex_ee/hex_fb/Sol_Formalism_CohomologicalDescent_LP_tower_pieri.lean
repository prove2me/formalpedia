-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.tower_pieri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:51:25.565257+00:00
-- url     : https://prove2.me/submissions/3805f1fa-baec-4de9-b103-03289472f0e3

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_e3.hex_3e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightDominantHolds
import Definitions.hex_2e.hex_6f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightSuccessive
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
import Definitions.hex_48.hex_11.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_GeneratedHighestWeightHolds
import Definitions.hex_f9.hex_93.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PieriGenerated
import Theorems.hex_c8.hex_56.Thm_Formalism_CohomologicalDescent_LP_TowerPieri_of
import Theorems.hex_70.hex_10.Thm_Formalism_CohomologicalDescent_LP_completeReducibility_holds
import Theorems.hex_d6.hex_46.Thm_Formalism_CohomologicalDescent_LP_highestWeightDominant_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution : TowerPieri := TowerPieri_of completeReducibility_holds highestWeightDominant_holds
end Formalism.CohomologicalDescent.LP
