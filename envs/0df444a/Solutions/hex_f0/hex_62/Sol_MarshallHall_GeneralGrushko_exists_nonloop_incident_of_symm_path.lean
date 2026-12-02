-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_nonloop_incident_of_symm_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:29:35.794484+00:00
-- url     : https://prove2.me/submissions/7fe4b8c9-7e1b-44d0-961e-41e49f55482b

import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_d4.hex_26.Thm_MarshallHall_GeneralGrushko_removePath_cons
import Theorems.hex_18.hex_b0.Thm_MarshallHall_GeneralGrushko_removePath_nil
import Theorems.hex_09.hex_eb.Thm_MarshallHall_GeneralGrushko_removePotential_eq_one_of_ne
import Theorems.hex_00.hex_a1.Thm_MarshallHall_GeneralGrushko_removePotential_eq_vertex
import Theorems.hex_26.hex_d1.Thm_MarshallHall_GeneralGrushko_removeSymmPath_cons
import Theorems.hex_48.hex_0d.Thm_MarshallHall_GeneralGrushko_removeSymmPath_nil
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.GeneralGrushko.removePath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removePath_nil
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_one_of_ne
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_vertex
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_nil
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b)
    (hab : (show V from a) ≠ (show V from b)) :
    ∃ e : AllArrow (V := V),
      (allArrowSource e = (show V from b) ∨
        allArrowTarget e = (show V from b)) ∧
      allArrowSource e ≠ allArrowTarget e := by
  revert hab
  induction p with
  | nil =>
      intro hab
      exact (hab rfl).elim
  | @cons a c p e ih =>
      intro hab
      let e' := symmOrientedArrow e
      by_cases hloop : allArrowSource e' = allArrowTarget e'
      · have hloop' :
            allArrowSource (symmOrientedArrow e) =
              allArrowTarget (symmOrientedArrow e) := by
          simpa [e'] using hloop
        have hac : (show V from a) = (show V from c) := by
          calc
            (show V from a) = allArrowSource (symmOrientedArrow e) :=
              (symmOrientedArrow_source e).symm
            _ = allArrowTarget (symmOrientedArrow e) := hloop'
            _ = (show V from c) := symmOrientedArrow_target e
        obtain ⟨f, hinc, hne⟩ := ih (by
          intro hstart
          apply hab
          exact hstart.trans hac)
        refine ⟨f, ?_, hne⟩
        rcases hinc with hs | ht
        · exact Or.inl (hs.trans hac)
        · exact Or.inr (ht.trans hac)
      · refine ⟨e', Or.inr (by simpa [e'] using
          (symmOrientedArrow_target e)), hloop⟩
end MarshallHall.GeneralGrushko
