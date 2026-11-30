-- Prove2me | solution 1 for NRR.TopBottomSeparator.toNiceMV_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:03:44.911117+00:00
-- url     : https://prove2.me/submissions/44481c6c-a8af-4d65-8da1-98c7391d9723

import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [MetricSpace X] [Nonempty X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X)
    (x : X) (t : SignedInterval) :
    S.toNiceMV.eval x t = S.signedDistance (x, t) :=
  rfl
end NRR.TopBottomSeparator
