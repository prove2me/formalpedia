-- Prove2me | solution 1 for P2M_Formalism_AtG_PlacesLyingOver_vw_mul__2a8dfb2ccd88
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:57:42.055373+00:00
-- url     : https://prove2.me/submissions/f30f08ac-b726-4766-a03d-877f5f636edf

import Mathlib
import Definitions.hex_d6.hex_5d.Def_Formalism_LocalToGlobal_ExponentGrids_SecondComplementClosedValuation
import Definitions.hex_dd.hex_1a.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_NormaliserValuationBound
import Definitions.hex_a1.hex_0a.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PBrDiv
import Definitions.hex_af.hex_25.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_ArithmeticBoundCyclicTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw conjPl PlOver)
open Formalism.CG (HCdeg HCDplus HCDminus)
open Formalism.D5 (PhiSet E0)
open Formalism.LFunctionChainParameters.characterSumData (ArithData)
open Formalism.RankGapBounds.WeightedMeanData (Consts)
open Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.LChain2 Formalism.LFunctionChainParameters.LChain6
open Formalism.LFunctionChainParameters.LBrDiv (plOf TypePrimeCostDeviationBound)
noncomputable section
open Formalism Formalism.AtG
open Formalism.AtG.PlacesLyingOver
open Formalism.DivisionValues.PlaceSumConjugation
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.AtG.PlacesLyingOver
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    vw w (a * b) = vw w a + vw w b := by
  unfold vw
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton]
  exact FractionalIdeal.count_mul K w
    ((FractionalIdeal.spanSingleton_ne_zero_iff).2 ha)
    ((FractionalIdeal.spanSingleton_ne_zero_iff).2 hb)
end Formalism.AtG.PlacesLyingOver
