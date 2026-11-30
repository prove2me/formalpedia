-- Prove2me | solution 1 for LateralTheory.Fin.PrismAlexanderWhitneySwapChainHomotopy.etale_steenrod_acyclic_models_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:53:28.470043+00:00
-- url     : https://prove2.me/submissions/420a2a93-fcd5-415e-97c7-0c4ef22d50b8

import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
import Definitions.hex_56.hex_f6.Def_Development_EtaleCohomology_TateTwists_LeafAwPf
import Definitions.hex_c0.hex_68.Def_Development_EtaleCohomology_TateTwists_LeafWaPf
import Definitions.hex_76.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleSteenrodPrismHomotopyOfAcyclicAlexanderWhit
import Definitions.hex_bc.hex_df.Def_Development_EtaleCohomology_TateTwists_EtaleSteenrodWhitneyAlexanderCompatibilityOfComp
import Theorems.hex_3c.hex_63.Thm_LateralTheory_EtaleFoundations_SteenPf_leaf_acyc_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.PrismAlexanderWhitneySwapChainHomotopy
namespace LateralTheory.Fin.PrismAlexanderWhitneySwapChainHomotopy
theorem _root_.solution : LateralTheory.EtaleFoundations.SteenPf.leaf_acyc := by
  apply LateralTheory.EtaleFoundations.SteenPf.leaf_acyc_of
end LateralTheory.Fin.PrismAlexanderWhitneySwapChainHomotopy
