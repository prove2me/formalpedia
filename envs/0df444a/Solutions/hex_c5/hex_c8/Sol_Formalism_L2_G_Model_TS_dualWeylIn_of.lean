-- Prove2me | solution 1 for Formalism.L2.G.Model.TS.dualWeylIn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:09:39.201529+00:00
-- url     : https://prove2.me/submissions/0b1378e8-754e-402a-a9b5-ddd5429eac85

import Definitions.hex_c4.hex_2a.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_DualWeylIn
import Definitions.hex_f1.hex_66.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_FinalW
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_22.hex_00.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ColSums
import Definitions.hex_94.hex_97.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_ProdBlockEmbMonomial
import Definitions.hex_30.hex_96.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_FockPairingDividedAdjoint
import Definitions.hex_c9.hex_89.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_FockPairingRowAction
import Definitions.hex_de.hex_83.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_FockPairingHighestWeightProof
import Definitions.hex_fa.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_CwlApplyWordAppendSingle
import Definitions.hex_90.hex_c6.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_LowerTriangularOverField
import Definitions.hex_93.hex_a5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_WeylFormNondegenerateGlobal
import Theorems.hex_02.hex_e0.Thm_Formalism_L2_G_Model_TS_tsc_toK_apply
import Theorems.hex_6d.hex_84.Thm_Formalism_L2_G_Model_TS_tsc_norm_ne
import Theorems.hex_06.hex_98.Thm_Formalism_L2_G_Model_TS_tsc_coeff_pair
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model Formalism.L2.G.Model.TS
open Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.INST
namespace Formalism.L2.G.Model.TS
theorem _root_.solution (hA : FockRWordAdj) (hH : FockPairingHighestWeight) (hN : HWNorm) (hC : CoeffWord) (hL : LowerTriK) :
    DualWeylIn := by
  intro O K _ _ _ _ _ _ r n hn ν hν Q hQ H
  refine (hL O K r n ν Q hQ).1 fun e he => ?_
  have hc := tsc_norm_ne hN K hn ν
  rcases tsc_coeff_pair hA hH hC hn ν hν Q hQ e he with h0 | h1
  · exact ⟨0, by rw [map_zero, h0]⟩
  · obtain ⟨z, hz⟩ := H (toK O K (applyWord O (transposeWord (wordOf e)) (hw O hn ν)))
      (Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, rfl⟩))
    rw [tsc_toK_apply, ← lclosedeq_applyWord_map, lclosedeq_hw_map, h1] at hz
    exact ⟨z, (mul_right_cancel₀ hc hz).symm⟩
end Formalism.L2.G.Model.TS
