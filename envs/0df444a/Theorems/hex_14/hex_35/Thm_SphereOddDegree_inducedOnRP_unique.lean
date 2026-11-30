-- Prove2me | Theorems.hex_14.hex_35.Thm_SphereOddDegree_inducedOnRP_unique
-- name    : SphereOddDegree.inducedOnRP_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:51.411588+00:00
-- url     : https://prove2.me/theorems/14353901-0035-446b-9fd0-d5539a2aee4d
-- title:
--   Sphere Odd Degree: induced On RP unique
-- statement:
--   The descended map is uniquely determined by the pointwise commutative square.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L263-L270
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L263-L270

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_unique
  {n : ℕ}
  {f : C(Sphere n, Sphere n)}
  (hf : IsOddMap f)
  {g : C(RP n, RP n)}
  (hg : ∀ x : Sphere n, g (proj n x) = proj n (f x)) :
  g = inducedOnRP f hf := by sorry
