-- Prove2me | solution 1 for WlocSk.nilradical_unimodular_conj_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:38:43.11313+00:00
-- url     : https://prove2.me/submissions/f71cdd68-c39d-4320-8b54-51e0a035773e

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_9b.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ProductDecompositionHolds
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_46.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalUnimodularConjInvariant
import Theorems.hex_8b.hex_53.Thm_WlocSk_HM_nUnimod_core
import Theorems.hex_52.hex_3d.Thm_WlocSk_HM_nilradical_weight_upper_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ENNReal NNReal Pointwise
open WlocSk
namespace WlocSk
theorem _root_.solution : NUnimod := fun k r z μN hz hT hN hNc h hh m₀ hm₀ =>
  HM.nUnimod_core HM.nilradical_weight_upper_block k r z μN hz hT hN hNc h hh m₀ hm₀
end WlocSk
