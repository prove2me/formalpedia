-- Prove2me | solution 1 for LateralTheory.Ext.etale_roots_of_unity_reduction_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T00:38:27.480059+00:00
-- url     : https://prove2.me/submissions/3886fb33-4125-497c-8e0a-d4e14c2ff053

import Definitions.hex_ca.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleRootsOfUnityReductionMapGenerator
import Definitions.hex_05.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistReductionResolutionMapGeneratorStatement
import Definitions.hex_3f.hex_94.Def_Development_EtaleCohomology_KummerExtensions_EtaleRootsOfUnityReductionGenerator
import Theorems.hex_71.hex_cf.Thm_GlobalTheory_T_tateTwistReductionResolutionMap_generator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace LateralTheory.Ext
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleRootsOfUnityReductionMapGenerator := GlobalTheory.T.tateTwistReductionResolutionMap_generator
end LateralTheory.Ext
