-- Prove2me | solution 1 for NRR.NiceMV.not_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:55:53.618364+00:00
-- url     : https://prove2.me/submissions/f5ef8bc7-7a2f-448c-9959-bd8e90b80e47

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Theorems.hex_4d.hex_cf.Thm_NRR_NiceMV_eval_right_pos


set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) (x : X) :
    ¬ φ.Zero x SignedInterval.right :=
  fun h => (ne_of_gt (φ.eval_right_pos x)) h
end NRR.NiceMV
