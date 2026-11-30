-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.SectionsFourToSixTransfer.defect_bound_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T10:46:55.346463+00:00
-- url     : https://prove2.me/submissions/903f9183-4e6c-4053-8e48-739ad8e955d8

import Definitions.hex_57.hex_f5.Def_Formalism_SizeWindowBrackets_TranslateWordBoundHypotheses
import Definitions.hex_60.hex_fb.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LevelOfCongruence
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_bd.hex_f8.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SecondPriceSumWeightsUncovered
import Theorems.hex_82.hex_3a.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_bernoulli_level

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
namespace Formalism.LFunctionChainParameters.SectionsFourToSixTransfer
theorem _root_.solution : DefectBound := by
  intro f T hT
  have h := bernoulli_level f hT
  have hy : 0 < T - 1 := by linarith
  have hT0 : 0 < T := by linarith
  have hf : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg _
  have h2 : (f : ℝ) / (T - 1) ≤ 2 * (f : ℝ) / T := by
    rw [div_le_div_iff₀ hy hT0]; nlinarith
  linarith
end Formalism.LFunctionChainParameters.SectionsFourToSixTransfer
