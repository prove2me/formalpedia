-- Prove2me | solution 2 for NRR.NiceMV.continuous_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:52:11.054729+00:00
-- url     : https://prove2.me/submissions/2a7a29e7-f462-406e-891a-09ca1500e199

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
theorem solution
    (φ : NiceMV X) :
    Continuous fun z : X × SignedInterval =>
      φ.eval z.1 z.2 := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
