-- Prove2me | solution 2 for GlobalTheory.GapIn.hyp_of_uniqGap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:28:07.475244+00:00
-- url     : https://prove2.me/submissions/024c9091-cbe6-480b-8521-b6e359679219

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_52.hex_60.Def_CompanionTheory_AutomorphicTheory_PieriRules_InfinitesimalCharacterDiscreteSeries
import Definitions.hex_8c.hex_0e.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanGapSmall
import Definitions.hex_a9.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsFD
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HypOfUniqGap
import Theorems.hex_67.hex_e8.Thm_CompanionTheory_PieriExpansion_hypsG_of_zuck
import Theorems.hex_c3.hex_87.Thm_CompanionTheory_Zuck_zuckerman_gap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GapIn
namespace GlobalTheory.GapIn
theorem _root_.solution : GlobalTheory.GapIn.UniqGap → GlobalTheory.GapIn.Hyp :=
  fun h => ⟨CompanionTheory.PieriExpansion.hypsG_of_zuck CompanionTheory.Zuck.zuckerman_gap, h, Formalism.L2.SG.OwnFacts.factMultOne.out,
    Formalism.L2.SG.OwnFacts.FD.factDsigHC.out⟩
end GlobalTheory.GapIn
