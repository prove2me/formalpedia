-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.SuppIn.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:28:56.259051+00:00
-- url     : https://prove2.me/submissions/199d84e0-4378-4b98-b68f-617798a0121d

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
variable {R : Type} [CommRing R]
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace SuppIn
theorem _root_.solution {n : ℕ} {s : Set ℤ} {α : Type} (t : Finset α) (f : α → GLLaurent R n)
    (h : ∀ a ∈ t, SuppIn s (f a)) : SuppIn s (∑ a ∈ t, f a) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact SuppIn.zero s
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact SuppIn.add (h a (Finset.mem_insert_self a t)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
end SuppIn
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
