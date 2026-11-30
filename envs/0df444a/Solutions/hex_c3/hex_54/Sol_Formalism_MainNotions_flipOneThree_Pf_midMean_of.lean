-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.midMean_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:49:19.805326+00:00
-- url     : https://prove2.me/submissions/2fce7c6e-47b4-44b7-bb4f-81a6ce8d2f8c

import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
import Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts
import Definitions.hex_23.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MidMeanOf
import Theorems.hex_83.hex_49.Thm_Formalism_MainNotions_flipOneThree_Pf_avg_of
import Theorems.hex_7f.hex_d2.Thm_Formalism_MainNotions_flipOneThree_Pf_keyIneq_of
import Theorems.hex_97.hex_85.Thm_Formalism_MainNotions_flipOneThree_Pf_meanX_of
import Theorems.hex_be.hex_c8.Thm_Formalism_MainNotions_flipOneThree_Pf_mean_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h61a : RhoSumLowerBoundEdge) (h60ab : RhoUpperBoundSmallDepth) (hE : RestEdge) (hD : RestDims) (K : Cst)
    (hK : K.Pos) : MidMean D K (FM K) := fun hA X hF R =>
  have hk := keyIneq_of D K hA h61a h60ab hE hD X hF.1 R
  mean_of K hK X hF.2.2.2 R (avg_of hD K X hF.2.1 R hk 0 (Nat.zero_le _)) (avg_of hD K X hF.2.1 R hk X.ccl le_rfl)
    (meanX_of D K hK hA X hF.2.2.1 R)
end Formalism.MainNotions.flipOneThree.Pf
