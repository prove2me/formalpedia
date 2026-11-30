-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.TE.card_LLset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:09:53.963248+00:00
-- url     : https://prove2.me/submissions/7c27a44e-84fd-4b2a-ac5c-81b74352627f

import Definitions.hex_3b.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfParts
import Definitions.hex_fd.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ReflectionMemGlevCastSucc
import Mathlib
import Definitions.hex_bc.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CardFinRange
import Theorems.hex_f5.hex_37.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_LLset_eq_image
import Theorems.hex_b4.hex_27.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_card_fin_range
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section Dict
variable {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) (j : ℤ) {L₁ N₁ : ℕ}
variable {F} {j}
private theorem segE_lt_lemma_7 (J : ℤ) {a b : Fin (segN F J)} : segE F J a < segE F J b ↔ a < b := by
  unfold segE
  rw [Subtype.coe_lt_coe]
  exact OrderIso.lt_iff_lt _
private theorem segE_inj_lemma_10 (J : ℤ) : Function.Injective (segE F J) := by
  intro a b h
  rcases lt_trichotomy a b with h' | h' | h'
  · exact absurd h (ne_of_lt ((segE_lt_lemma_7 J).mpr h'))
  · exact h'
  · exact absurd h (ne_of_gt ((segE_lt_lemma_7 J).mpr h'))
end Dict
end Formalism.MainNotions.SelectionLemmas.Pf.TE
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) (j : ℤ) {L₁ N₁ : ℕ}
variable {F} {j}
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
theorem _root_.solution (hV : F.Valid L₁ N₁) (j : ℤ) : (F.LLset j).card = segN F j - r - r := by
  rw [LLset_eq_image hV j, Finset.card_image_of_injective _ (segE_inj_lemma_10 j),
    card_fin_range _ _ _ (Nat.sub_le _ _)]
end Formalism.MainNotions.SelectionLemmas.Pf.TE
