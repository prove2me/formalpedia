-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain.top_each_bound_sized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:26:13.305811+00:00
-- url     : https://prove2.me/submissions/25dc32fa-4924-4fdc-ba9f-41e49c2c15a8

import Definitions.hex_25.hex_bb.Def_Formalism_SizeWindowBrackets_SChain
import Definitions.hex_60.hex_fb.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LevelOfCongruence
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
import Theorems.hex_6f.hex_a4.Thm_Formalism_LFunctionChainParameters_LChain_top_each_bound
import Theorems.hex_b5.hex_8b.Thm_Formalism_LFunctionChainParameters_LChain_errX5at_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.ConditionalMainTheorem Formalism.LFunctionChainParameters.LErr
namespace Formalism.LFunctionChainParameters.LChain
theorem _root_.solution : CoreTopEachSized := by
  intro H _ _ _ W _ _ Top _ m f Dd C Xpp eK K D ell N TT T2 a w eT eP hId hLed hWin hBN hX u0
  have h1 := top_each_bound Dd C Xpp D ell N TT a w eT eP hId hLed u0
  have h2 := errX5at_le Dd C Xpp eK K hWin hX u0
  have hx : 1 ≤ Dd.x := hWin.1.1
  have hnT : Dd.nT = (TT.card : ℝ) := by
    unfold Data.nT
    rw [Fintype.card_congr eT, Fintype.card_coe]
  obtain ⟨hB0, hNc⟩ := hBN
  have hbr : ErrText Dd
      ≤ errorBracketSizeWindows Dd.x Dd.ε (Fintype.card H) TT.card T2.card m Dd.b Dd.k Dd.a := by
    unfold ErrText errorBracketSizeWindows
    rw [hnT]
    gcongr
  have hp : 0 ≤ Dd.x ^ (CErr C * Dd.ε) := Real.rpow_nonneg (by linarith) _
  have := mul_le_mul_of_nonneg_left hbr hp
  linarith
end Formalism.LFunctionChainParameters.LChain
