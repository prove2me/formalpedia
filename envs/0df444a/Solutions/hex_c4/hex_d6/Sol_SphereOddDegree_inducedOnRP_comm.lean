-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:13.705427+00:00
-- url     : https://prove2.me/submissions/68de4010-aa9e-4851-90df-335a60df4fe4

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
  {n : ℕ}
  (f : C(Sphere n, Sphere n))
  (hf : IsOddMap f) :
  ∀ x : Sphere n,
    inducedOnRP f hf (proj n x) = proj n (f x) := by
  intro x
  rfl
end SphereOddDegree
