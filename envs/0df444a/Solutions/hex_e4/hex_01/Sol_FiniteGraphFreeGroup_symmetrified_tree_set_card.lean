-- Prove2me | solution 1 for FiniteGraphFreeGroup.symmetrified_tree_set_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:00:56.131223+00:00
-- url     : https://prove2.me/submissions/5a534cd0-83f9-4c1c-9c33-523492931292

import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Theorems.hex_c0.hex_6c.Thm_FiniteGraphFreeGroup_symmetrified_tree_card

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V]
namespace FiniteGraphFreeGroup
theorem _root_.solution [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (T : WideSubquiver (Symmetrify V)) [Arborescence T] :
    Fintype.card (wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T) :
      Set (Quiver.Total V)) = Fintype.card V - 1 := by
  rw [← Fintype.card_congr (wideTotalEquiv (wideSubquiverSymmetrify T))]
  exact symmetrified_tree_card T
end FiniteGraphFreeGroup
