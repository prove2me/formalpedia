-- Prove2me | solution 1 for MarshallHall.forgetSubquiverPath_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:09:02.419665+00:00
-- url     : https://prove2.me/submissions/d20d39b3-9eea-4d99-8452-3d2318fb1b37

import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
attribute [local instance] _p2m_inst_isIso_of_symm
namespace MarshallHall
theorem _root_.solution {V : Type u} [Quiver V]
    {P : WideSubquiver V} {a : P} :
    forgetSubquiverPath (Path.nil : @Path P P.quiver a a) = Path.nil := rfl
end MarshallHall
