-- Prove2me | solution 1 for NRR.NiceMV.continuous_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:51:24.782918+00:00
-- url     : https://prove2.me/submissions/ac4c22d4-a72f-406e-92a8-6235812ae7c0

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice

set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) :
    Continuous fun z : X × SignedInterval =>
      φ.eval z.1 z.2 :=
  φ.evalMap.continuous
end NRR.NiceMV
