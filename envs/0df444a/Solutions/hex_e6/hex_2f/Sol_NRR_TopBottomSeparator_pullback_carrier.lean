-- Prove2me | solution 1 for NRR.TopBottomSeparator.pullback_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:03:34.193211+00:00
-- url     : https://prove2.me/submissions/8d23f47b-4335-4c6c-acef-4141a313b3d7

import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) (f : C(Y, X)) :
    (S.pullback f).carrier =
      (fun z : Y × SignedInterval => (f z.1, z.2)) ⁻¹' S.carrier :=
  rfl
end NRR.TopBottomSeparator
