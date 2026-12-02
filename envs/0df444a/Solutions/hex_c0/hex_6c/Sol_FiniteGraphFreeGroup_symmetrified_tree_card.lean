-- Prove2me | solution 1 for FiniteGraphFreeGroup.symmetrified_tree_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:00:32.590297+00:00
-- url     : https://prove2.me/submissions/e10158b5-0ba2-4342-b446-c304ff231c1e

import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Theorems.hex_0c.hex_5f.Thm_FiniteGraphFreeGroup_arborescence_card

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
    Fintype.card (Quiver.Total (wideSubquiverSymmetrify T)) = Fintype.card V - 1 := by
  classical
  letI : Fintype (Symmetrify V) := Fintype.ofEquiv V (Equiv.refl _)
  letI : ∀ a b : Symmetrify V,
      Fintype (@Quiver.Hom (Symmetrify V) (Quiver.symmetrifyQuiver V) a b) :=
    fun a b => by
      change Fintype ((@Quiver.Hom V _ a b) ⊕ (@Quiver.Hom V _ b a))
      exact @instFintypeSum (@Quiver.Hom V _ a b) (@Quiver.Hom V _ b a)
        (‹∀ x y : V, Fintype (x ⟶ y)› a b) (‹∀ x y : V, Fintype (x ⟶ y)› b a)
  rw [← Fintype.card_congr (symEdgeEquiv T)]
  have hcard : Fintype.card (Symmetrify V) = Fintype.card V :=
    Fintype.card_congr (Equiv.refl V)
  simpa [hcard] using (arborescence_card T)
end FiniteGraphFreeGroup
