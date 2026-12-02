-- Prove2me | solution 1 for MarshallHall.retractBasisElement_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:09:03.37086+00:00
-- url     : https://prove2.me/submissions/763c0f1d-0f6c-4f35-8b8a-75bd325f6f6f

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
theorem _root_.solution {X K : Type u} [Group K]
    (B : FreeGroupBasis X K) (Y : Set X) :
    retractBasisElement B Y (1 : K) = 1 := by
  unfold retractBasisElement
  rw [B.repr.map_one, (basisRetraction Y).map_one, (subsetBasisHom B Y).map_one]
  rfl
end MarshallHall
