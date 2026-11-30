-- Prove2me | solution 1 for NRR.NiceMV.ofFunction_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:50:32.744565+00:00
-- url     : https://prove2.me/submissions/6a1d0d04-09a4-4320-8a82-c6eb607a5f77

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice

set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (f : X → SignedInterval → ℝ)
    (hf : Continuous fun z : X × SignedInterval => f z.1 z.2)
    (hleft : ∀ x, f x SignedInterval.left < 0)
    (hright : ∀ x, 0 < f x SignedInterval.right)
    (x : X) (y : SignedInterval) :
    (ofFunction f hf hleft hright).eval x y = f x y := rfl
end NRR.NiceMV
