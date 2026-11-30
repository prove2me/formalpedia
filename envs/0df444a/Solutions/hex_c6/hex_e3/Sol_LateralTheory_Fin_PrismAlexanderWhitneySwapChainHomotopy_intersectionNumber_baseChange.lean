-- Prove2me | solution 1 for LateralTheory.Fin.PrismAlexanderWhitneySwapChainHomotopy.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:07:45.76442+00:00
-- url     : https://prove2.me/submissions/b6d53720-7590-4c2e-9c31-fe8b7c02cc7a

import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
import Definitions.hex_56.hex_f6.Def_Development_EtaleCohomology_TateTwists_LeafAwPf
import Definitions.hex_c0.hex_68.Def_Development_EtaleCohomology_TateTwists_LeafWaPf
import Definitions.hex_76.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleSteenrodPrismHomotopyOfAcyclicAlexanderWhit
import Definitions.hex_bc.hex_df.Def_Development_EtaleCohomology_TateTwists_EtaleSteenrodWhitneyAlexanderCompatibilityOfComp
import Theorems.hex_20.hex_a9.Thm_LateralTheory_Fin_PrismAlexanderWhitneySwapChainHomotopy_etale_steenrod_power_operation_properties_of_components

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
theorem _root_.solution : LateralTheory.EtaleFoundations.PrismAlexanderWhitneySwapChainHomotopy := etale_steenrod_power_operation_properties_of_components
end LateralTheory.Fin.PrismAlexanderWhitneySwapChainHomotopy
