-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.TE.dict_lateV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:28:38.988637+00:00
-- url     : https://prove2.me/submissions/8c253085-046f-4b03-ac06-f21ee98d6b39

import Definitions.hex_3b.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfParts
import Definitions.hex_fd.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ReflectionMemGlevCastSucc
import Mathlib
import Definitions.hex_bc.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CardFinRange
import Theorems.hex_46.hex_68.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_r_le_segN
import Theorems.hex_9a.hex_ff.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_dict_tau
import Theorems.hex_7d.hex_8c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_dict_LL
import Theorems.hex_d9.hex_95.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_card_LLset
import Theorems.hex_a8.hex_07.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_two_r_le
import Theorems.hex_a3.hex_a8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_card_LLset_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) (j : ℤ) {L₁ N₁ : ℕ}
variable {F} {j}
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
theorem _root_.solution (hV : F.Valid L₁ N₁) (i : Fin (segN F j)) (h : segN F j - r ≤ i.val + r) : Even (segE F j i) := by
  obtain ⟨_, _, _, _, hTT, _, hLL, _⟩ := id hV
  have hr := r_le_segN hV j
  have h2r := two_r_le hV j
  have hiv := i.isLt
  by_cases hi : segN F j - r ≤ i.val
  · have hi' : i.val - (segN F j - r) < r := by omega
    have he := (dict_tau hV i ⟨i.val - (segN F j - r), hi'⟩).mpr
      (by show i.val = segN F j - r + (i.val - (segN F j - r)); omega)
    rw [he]
    exact (hTT j _ hi').2
  · have hin : segE F j i ∈ F.LLset j := (dict_LL hV i).mpr ⟨by omega, by omega⟩
    have hcnt := card_LLset_le hV i (by omega) (by omega)
    have hcard := card_LLset hV j
    exact (((hLL j).2.1 _ hin) (Or.inr (by rw [hcnt, hcard]; omega))).1
end Formalism.MainNotions.SelectionLemmas.Pf.TE
