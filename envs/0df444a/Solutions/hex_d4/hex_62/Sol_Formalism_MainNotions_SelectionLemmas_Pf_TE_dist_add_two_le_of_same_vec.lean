-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.TE.dist_add_two_le_of_same_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:27.457525+00:00
-- url     : https://prove2.me/submissions/09b2120d-9320-4a56-83e6-b5540291b442

import Definitions.hex_63.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FourHundredSixteenLeA
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
import Definitions.hex_64.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DistAddTwoLeOfSameVec
import Theorems.hex_b5.hex_f0.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_dist_cast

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace Formalism.MainNotions.SelectionLemmas.Pf.T
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
theorem _root_.solution {F : Frames n' r} {j : ℤ} {i i' : Fin (segN F j)} (h : i < i')
    (hv : (segLL F j).vec i = (segLL F j).vec i') : F.dist j (segE F j i') + 2 ≤ F.dist j (segE F j i) := by
  have hm : segE F j i < segE F j i' := by
    unfold segE
    exact_mod_cast ((F.letters j).orderIsoOfFin rfl).strictMono h
  have hmem : ∀ k : Fin (segN F j), segE F j k ∈ F.letters j := fun k => by
    unfold segE
    exact ((F.letters j).orderIsoOfFin rfl k).2
  have h1 := dist_cast (hmem i)
  have h2 := dist_cast (hmem i')
  have hv' : decide (Even (segE F j i)) = decide (Even (segE F j i')) := hv
  rw [decide_eq_decide] at hv'
  have h3 : segE F j i + 1 ≠ segE F j i' := by
    intro he
    rw [← he, Int.even_add_one] at hv'
    tauto
  omega
end Formalism.MainNotions.SelectionLemmas.Pf.TE
