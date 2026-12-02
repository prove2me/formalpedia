-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_nielsen_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:12:55.926659+00:00
-- url     : https://prove2.me/submissions/19e053bb-ef9a-4d88-adc0-97e50a60c119

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_77.hex_29.Thm_MarshallHall_GeneralGrushko_nielsenMinLength_spec

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ} (x : Fin n → G ∗ H) :
    ∃ y, NielsenEquivalent x y ∧ NielsenMinimal y ∧
      tupleFactorLength y = nielsenMinLength x := by
  classical
  obtain ⟨y, hy, hlen⟩ := nielsenMinLength_spec x
  refine ⟨y, hy, ?_, hlen⟩
  intro z hyz
  have hxz : NielsenEquivalent x z :=
    Relation.ReflTransGen.trans hy hyz
  have hmin := Nat.find_min'
    (show ∃ k, NielsenLengthRepresented x k from
      ⟨tupleFactorLength x, x, Relation.ReflTransGen.refl, rfl⟩)
    (show NielsenLengthRepresented x (tupleFactorLength z) from
      ⟨z, hxz, rfl⟩)
  rw [hlen]
  exact hmin
end MarshallHall.GeneralGrushko
