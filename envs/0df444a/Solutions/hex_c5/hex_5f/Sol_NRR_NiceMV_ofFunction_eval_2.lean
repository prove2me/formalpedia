-- Prove2me | solution 2 for NRR.NiceMV.ofFunction_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:30:16.666177+00:00
-- url     : https://prove2.me/submissions/f32975c6-32ce-476a-8f31-f308dc4762d4

import Mathlib
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
theorem solution
    (f : X → SignedInterval → ℝ)
    (hf : Continuous fun z : X × SignedInterval => f z.1 z.2)
    (hleft : ∀ x, f x SignedInterval.left < 0)
    (hright : ∀ x, 0 < f x SignedInterval.right)
    (x : X) (y : SignedInterval) :
    (ofFunction f hf hleft hright).eval x y = f x y := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ofFunction; try unfold eval; first | fun_prop | continuity | measurability | simp_all | aesop)
