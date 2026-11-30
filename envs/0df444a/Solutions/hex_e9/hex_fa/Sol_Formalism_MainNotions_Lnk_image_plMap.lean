-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.image_plMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:53:38.502914+00:00
-- url     : https://prove2.me/submissions/37744add-1ff2-49b1-9917-7f054a7f9dc9

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_e1.hex_39.Thm_Formalism_MainNotions_Lnk_plMap_injective
import Theorems.hex_8e.hex_fa.Thm_Formalism_MainNotions_Lnk_plMap_mem
import Theorems.hex_cb.hex_5d.Thm_Formalism_MainNotions_Lnk_card_Tau

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (D : D7) (e : Formalism.HC.Frame) (he : D.R.toFrame = e) :
    (Finset.univ : Finset D.what₂.Tau).image (plMap D e) = PhiSet (H := e.A) := by
  apply Finset.eq_of_subset_of_card_le
  · intro g hg
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hg
    exact plMap_mem D e τ
  · rw [Finset.card_image_of_injective _ (plMap_injective D e he), Finset.card_univ, card_Tau, card_PhiSet,
      ← he]
    exact le_of_eq rfl
end Formalism.MainNotions.Lnk
