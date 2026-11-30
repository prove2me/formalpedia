-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sgAll_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:11:24.048769+00:00
-- url     : https://prove2.me/submissions/2522050b-a967-4b37-8d0a-5c5eb899bfcc

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Theorems.hex_03.hex_a0.Thm_Formalism_MainNotions_flipOneThree_Pf_sg_pos_inj
import Theorems.hex_b1.hex_90.Thm_Formalism_MainNotions_flipOneThree_Pf_sg_seg_unique
import Theorems.hex_3a.hex_64.Thm_Formalism_MainNotions_G_TopChoiceBounds_bs_mono
import Theorems.hex_7e.hex_88.Thm_Formalism_MainNotions_G_TopChoiceBounds_bs_start_mem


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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.TopChoiceBounds
variable {n' : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (TT : Finset (Fin n')) (h2 : 2 ≤ numSeg TT) : Function.Injective (sgAll TT) := by
  rintro ⟨j, _ | i⟩ ⟨j', _ | i'⟩ h
  · have h' : segStart TT j = segStart TT j' := congrArg Subtype.val h
    obtain rfl := (bs_mono TT).injective h'
    rfl
  · exfalso
    have h' : segStart TT j = segPos TT j' i' := congrArg Subtype.val h
    have e := (bs_start_mem TT j).2
    rw [h'] at e
    exact (sg_pos_spec TT j' i').2.1 e
  · exfalso
    have h' : segPos TT j i = segStart TT j' := congrArg Subtype.val h
    have e := (bs_start_mem TT j').2
    rw [← h'] at e
    exact (sg_pos_spec TT j i).2.1 e
  · have h' : segPos TT j i = segPos TT j' i' := congrArg Subtype.val h
    obtain rfl := sg_seg_unique TT h2 j j' i i' h'
    rw [sg_pos_inj TT j h']
end Formalism.MainNotions.flipOneThree.Pf
