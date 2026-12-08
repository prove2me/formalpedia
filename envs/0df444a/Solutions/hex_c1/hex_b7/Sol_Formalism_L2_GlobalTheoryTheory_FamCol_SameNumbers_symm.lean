-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamCol.SameNumbers.symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T17:06:48.479093+00:00
-- url     : https://prove2.me/submissions/364a6a0d-ca45-4d90-a176-ead0aab2f78b

import Definitions.hex_62.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_FamCol
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Definitions.hex_38.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_ArithP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_bd.hex_f8.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SecondPriceSumWeightsUncovered
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Definitions.hex_4f.hex_33.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AnalyticFirstToLatticeDiscriminant
import Definitions.hex_34.hex_1b.Def_Formalism_LocalToGlobal_GlobalTheory_FamColP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamCol
open Formalism Formalism.BasicNotions Formalism.HN Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.DIV
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
  Formalism.LFunctionChainParameters.LChain2
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {W : H → Type} [∀ u0, Fintype (W u0)] {m : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.FamCol
namespace SameNumbers
theorem _root_.solution {I : Type} [Fintype I] {m : ℕ} {F F' : Fam I m} (h : SameNumbers F F') : SameNumbers F' F where
  du u := (h.du u).symm
  dM u := (h.dM u).symm
  T u := (h.T u).symm
  muN u := (h.muN u).symm
  muMaxN u := (h.muMaxN u).symm
  h u := (h.h u).symm
  muM u := (h.muM u).symm
  muMaxM u := (h.muMaxM u).symm
  EeJ u j := (h.EeJ u j).symm
  muCC := h.muCC.symm
  muMinCC := h.muMinCC.symm
  Fo := h.Fo.symm
  Ga := h.Ga.symm
  Ta := h.Ta.symm
  IO := h.IO.symm
  del := h.del.symm
  e0 := h.e0.symm
end SameNumbers
end Formalism.L2.GlobalTheoryTheory.FamCol
