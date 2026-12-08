-- Prove2me | solution 3 for WeilConjectures.Etale.DerivedPushCocycle.mapHomotopyCategoryPlus_map_quotient
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:13:43.594664+00:00
-- url     : https://prove2.me/submissions/e3f598a3-29ed-47d3-a93b-a4bd1f77caa7

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
theorem solution {F : A ⥤ B} [F.Additive]
    {L L' : CochainComplex.Plus A} (f : L ⟶ L') :
    F.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.quotient A).map f) =
      (HomotopyCategory.Plus.quotient B).map (F.mapCochainComplexPlus.map f) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
