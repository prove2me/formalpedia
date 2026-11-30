-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.SectionsFourToSixTransfer.Model.exp_forty_eq
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T04:38:03.377935+00:00
-- url     : https://prove2.me/submissions/f799fdf2-f88b-40e1-8fab-c6b99ea48713

import Definitions.hex_57.hex_f5.Def_Formalism_SizeWindowBrackets_TranslateWordBoundHypotheses
import Definitions.hex_60.hex_fb.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LevelOfCongruence
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_bd.hex_f8.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SecondPriceSumWeightsUncovered

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Real
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.SectionsFourToSixTransfer
open Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LatticeToWeightTransfer
open Formalism.LFunctionChainParameters.SectionsFourToSixTransfer.Model
namespace Formalism.LFunctionChainParameters.SectionsFourToSixTransfer.Model
theorem _root_.solution : Real.exp 40 = Real.exp 2 * Real.exp 2 * Real.exp 36 := by
  rw [← Real.exp_add, ← Real.exp_add]; norm_num
end Formalism.LFunctionChainParameters.SectionsFourToSixTransfer.Model
