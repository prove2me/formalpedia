-- Prove2me | solution 1 for NRR.TopBottomComplement.toSeparator_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:51:44.02629+00:00
-- url     : https://prove2.me/submissions/61db8a40-17cd-4399-8d3f-4361e2cbc74e

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement

set_option autoImplicit true
open NRR
open NRR.TopBottomComplement
variable {X : Type*} [TopologicalSpace X]
variable {carrier : Set (X × SignedInterval)}
namespace NRR.TopBottomComplement
theorem _root_.solution
    (D : TopBottomComplement X carrier)
    (hcarrier : IsClosed carrier) :
    (D.toSeparator hcarrier).carrier = carrier :=
  rfl
end NRR.TopBottomComplement
