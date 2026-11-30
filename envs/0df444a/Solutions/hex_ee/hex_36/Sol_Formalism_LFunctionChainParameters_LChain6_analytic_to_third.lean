-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain6.analytic_to_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:02:40.679204+00:00
-- url     : https://prove2.me/submissions/95637d05-ec91-44ec-b7f3-689fb9a93a8b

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
import Theorems.hex_15.hex_09.Thm_Formalism_LFunctionChainParameters_LChain6_modulus_v_eventually
import Theorems.hex_91.hex_a4.Thm_Formalism_LFunctionChainParameters_LChain6_inputs_fourth_to_third
import Theorems.hex_92.hex_96.Thm_Formalism_LFunctionChainParameters_LChain6_card_HA
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada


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
namespace Formalism.LFunctionChainParameters.LChain6
theorem _root_.solution : Core6ToCore6c := by
  intro ε A c' K cHH eK hε hε4 hA hc'
  obtain ⟨x1, h1⟩ := inputs_fourth_to_third ε A c' K cHH eK hε hε4 hA hc'
  obtain ⟨x2, h2⟩ := modulus_v_eventually ε A hε hA
  refine ⟨max x1 x2, ?_⟩
  rintro Cord eD eL CL eW KW x hx ⟨e, q, d, i1, i2, Ω, i3, W, i4, i5, m, k, C, N, TT, T2, a, btH, w, Fc, Rw, O, Lp,
    P, π, s, sB, BAD, Sig, η, κ, off, g₁, g₂, logOm, C0, cZ, cL, cE5, c5, C0S, heD, heL, hc1, hcHH, hCB, hc28, hPe, -, -, he,
    h25, hg1, hg2, hPer, hL, hB⟩
  obtain ⟨hv1, hv2⟩ := h2 x (le_trans (le_max_right _ _) hx) e q d he h25.2.2.1 h25.2.2.2.1 h25.2.2.2.2.1 h25.2.2.2.2.2.1
  exact ⟨e, q, d, i1, i2, Ω, i3, W, i4, i5, m, glob6 x ε k (hostV e q d) g₁ g₂ C.cHH, C, N, TT, T2, a, w, Fc, Rw, O, Lp, P, π,
    s, sB, BAD, Sig, η, g₁, g₂, logOm, C0, cZ, cL, cE5, c5, C0S, rfl, rfl, heD, heL, hcHH, hPe, he, h25, rfl, hg1, hg2, rfl,
    hPer, hL, fun o ho => h1 x (le_trans (le_max_left _ _) hx) (HA e) (W o) m _ _ k _ C N TT T2 (a o) (w o) (Fc o) (Rw o)
      (O o) η logOm C0 cZ cL cE5 c5 C0S κ off (btH o) g₁ g₂ (by rw [card_HA]; exact he) hv1 hv2 hCB hc28 hc1 hcHH (hB o ho)⟩
end Formalism.LFunctionChainParameters.LChain6
