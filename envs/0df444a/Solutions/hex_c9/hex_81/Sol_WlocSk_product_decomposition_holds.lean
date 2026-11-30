-- Prove2me | solution 1 for WlocSk.product_decomposition_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:28:42.01621+00:00
-- url     : https://prove2.me/submissions/f7e828d4-fd73-4df7-8831-45ee8463b88c

import Definitions.hex_09.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_HaarWN
import Definitions.hex_76.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_SubgroupHypothesisHolds
import Definitions.hex_9b.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ProductDecompositionHolds
import Theorems.hex_4f.hex_96.Thm_WlocSk_sProd_of
import Theorems.hex_f5.hex_6d.Thm_subgroup_hypothesis_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal Pointwise
open WlocSk
namespace WlocSk
theorem _root_.solution : SProd := sProd_of subgroup_hypothesis_holds
end WlocSk
