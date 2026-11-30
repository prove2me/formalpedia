-- Prove2me | solution 1 for Formalism.L2.Pj.vV_locMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:33:20.856548+00:00
-- url     : https://prove2.me/submissions/3f656e4b-d86f-4ab2-8c03-adeebaa81b14

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_1a.hex_21.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtOrd
import Theorems.hex_f4.hex_93.Thm_Formalism_L2_Pj_vV_alg_of_addVal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4c.hex_87.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_vL_eq_addVal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism Formalism.L2 Formalism.L2.Pj
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {A : Type*} [CommRing A] [Algebra O A] {ϖ : O}
variable (ζ : Pts O A) [IsDVRAt ζ]
  {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (F : Type) [Field F] [Algebra V F]
  [IsFractionRing V F] (ι : Loc ζ →+* V)
variable {ζ ι}
namespace Formalism.L2.Pj
theorem _root_.solution (hι : AddValPres ζ ι) {a : ↥(As O A)} {k : ℕ} (hk : vL ζ a = k) :
    vV V (locMap ζ F ι a) = k := by
  show vV V (algebraMap V F (ι (algebraMap _ (Loc ζ) a))) = k
  exact vV_alg_of_addVal (by rw [hι, ← vL_eq_addVal, hk])
end Formalism.L2.Pj
