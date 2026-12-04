-- Prove2me | solution 1 for Formalism.L2.places_over_q0_subset_avD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:38:20.548348+00:00
-- url     : https://prove2.me/submissions/fb1dfa14-6fa0-44e3-b108-dd6b56d42a97

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_a1.hex_17.Thm_Formalism_L2_av_subset_avD
import Theorems.hex_05.hex_cb.Thm_Formalism_L2_places_over_q0_subset_design
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution (D : D7) (i : D.ntw.Tw) : placesOverQ0 D ⊆ avD D (avDesign D) i := (places_over_q0_subset_design D i).trans (av_subset_avD D (avDesign D) i)
end Formalism.L2
