-- Prove2me | solution 1 for CompanionTheory.WaveGrid.weighted_bound_rotated_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:24:12.135495+00:00
-- url     : https://prove2.me/submissions/6dab04bc-cac3-4c5b-9c64-02965ffb6015

import Definitions.hex_85.hex_cd.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WeightedBoundRotatedUniformOfHypsG
import Definitions.hex_52.hex_60.Def_CompanionTheory_AutomorphicTheory_PieriRules_InfinitesimalCharacterDiscreteSeries
import Definitions.hex_8c.hex_0e.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanGapSmall
import Definitions.hex_cb.hex_82.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_ThmBFinal
import Theorems.hex_67.hex_e8.Thm_CompanionTheory_PieriExpansion_hypsG_of_zuck
import Theorems.hex_a0.hex_6e.Thm_CompanionTheory_WaveGrid_weighted_bound_rotated_uniform_of_hypsG
import Theorems.hex_c3.hex_87.Thm_CompanionTheory_Zuck_zuckerman_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
namespace CompanionTheory.WaveGrid
theorem _root_.solution : Formalism.MainNotions.RotatedPoints.WeightedBoundRotatedUniform :=
  weighted_bound_rotated_uniform_of_hypsG (CompanionTheory.PieriExpansion.hypsG_of_zuck CompanionTheory.Zuck.zuckerman_gap)
end CompanionTheory.WaveGrid
