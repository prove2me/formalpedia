-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenEquivalent_refl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:22:30.881616+00:00
-- url     : https://prove2.me/submissions/c4b9015b-1e3c-4b75-9fa5-8ff51957f303

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {A : Type*} [Group A] {n : ℕ}
    (x : Fin n → A) : NielsenEquivalent x x :=
  Relation.ReflTransGen.refl
end MarshallHall.GeneralGrushko
