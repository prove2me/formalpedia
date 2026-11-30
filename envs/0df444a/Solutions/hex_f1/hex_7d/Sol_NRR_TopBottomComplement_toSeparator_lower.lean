-- Prove2me | solution 1 for NRR.TopBottomComplement.toSeparator_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:51:55.173572+00:00
-- url     : https://prove2.me/submissions/1abaa49f-9c58-4106-8888-74d4d247ef16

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
    (D.toSeparator hcarrier).lower = D.lower :=
  rfl
end NRR.TopBottomComplement
