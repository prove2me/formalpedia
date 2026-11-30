-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain6.inputs_first_to_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:02:41.553883+00:00
-- url     : https://prove2.me/submissions/6b9e6ac7-e3c9-4e90-bd04-bf2274557b04

import Definitions.hex_8c.hex_f2.Def_Formalism_SizeWindowBrackets_SlopesFromSizeAndCount
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_a1.hex_0a.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PBrDiv
import Definitions.hex_bd.hex_f8.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SecondPriceSumWeightsUncovered
import Definitions.hex_1a.hex_e7.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsOrthonormalFrameComplement
import Definitions.hex_e4.hex_62.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_DisplayedInequalitySharpHalf
import Definitions.hex_88.hex_f8.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PSmall
import Definitions.hex_8d.hex_76.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LocalizationStructureHolds
import Definitions.hex_a7.hex_5f.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_ZetaNegReal
import Definitions.hex_11.hex_58.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChiEightNoRealZeroHypothesis
import Definitions.hex_4f.hex_33.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AnalyticFirstToLatticeDiscriminant
import Theorems.hex_87.hex_2d.Thm_Formalism_LFunctionChainParameters_LChain6_divisibility_of_inner_divisibility
import Theorems.hex_9a.hex_f5.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_Model_h6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix IsDedekindDomain
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain6
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
  Formalism.LFunctionChainParameters.LChain2 Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.LBr2 Formalism.LFunctionChainParameters.LBrDiv Formalism.LFunctionChainParameters.SectionsFourToSixTransfer
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {W : H → Type} [∀ u0, Fintype (W u0)] {m : ℕ}
namespace Formalism.LFunctionChainParameters.LChain6
theorem _root_.solution : Inputs6aToD (H := H) (W := W) (m := m) := by
  intro D ell G C cT N TT T2 a w Fm Rw η θ eK K CL logOm C0 g₁ g₂ hlg
    ⟨h1, h2, h3, h4, h5, hDiv, h6, h7, h8, h9, h10, h11, h12⟩ hThin hVal
  have hE0 := h9.1
  have hx : 0 ≤ G.x := le_trans zero_le_one hE0.1
  have hk : 0 ≤ G.k := le_trans zero_le_one hE0.2.2.2.2.2.2.2.2.2.1
  have hLa : 0 ≤ G.La := hE0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨d1, d2, d3, d4⟩ := divisibility_of_inner_divisibility D ell G C N TT T2 a w Fm Rw logOm C0 g₁ g₂ hx hk hLa hlg
    (fun u0 => (h1 u0).1.1) hDiv
  exact ⟨h1, h2, h3, h4, h5, d1, d2, d3, h6, h7, d4, h8, h9, ⟨h10, hThin, hVal⟩, h11, h12⟩
end Formalism.LFunctionChainParameters.LChain6
