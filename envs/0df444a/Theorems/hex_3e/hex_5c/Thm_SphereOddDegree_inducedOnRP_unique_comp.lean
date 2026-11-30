-- Prove2me | Theorems.hex_3e.hex_5c.Thm_SphereOddDegree_inducedOnRP_unique_comp
-- name    : SphereOddDegree.inducedOnRP_unique_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:38:19.809685+00:00
-- url     : https://prove2.me/theorems/3e5cbc1e-f671-5e31-8f09-f104a588a4d9
-- title:
--   Sphere Odd Degree: induced On RP unique comp
-- statement:
--   The descended map is uniquely determined by the bundled commutative square.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L275-L285
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L275-L285

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_unique_comp
  {n : ℕ}
  {f : C(Sphere n, Sphere n)}
  (hf : IsOddMap f)
  {g : C(RP n, RP n)}
  (hg : g.comp (proj n) = (proj n).comp f) :
  g = inducedOnRP f hf := by sorry
