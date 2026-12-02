-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenEquivalent_trans
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:13:08.456147+00:00
-- url     : https://prove2.me/submissions/3691a604-a449-44cc-b660-cb872aff6cef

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
    {x y z : Fin n → A} (hxy : NielsenEquivalent x y)
    (hyz : NielsenEquivalent y z) : NielsenEquivalent x z :=
  Relation.ReflTransGen.trans hxy hyz
end MarshallHall.GeneralGrushko
