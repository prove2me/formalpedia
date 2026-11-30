-- Prove2me | Theorems.hex_35.hex_93.Thm_SphereOddDegree_inducedOnRP_comp_proj
-- name    : SphereOddDegree.inducedOnRP_comp_proj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:36:42.591354+00:00
-- url     : https://prove2.me/theorems/35935d12-d91f-5217-9b0f-ce7eb6327329
-- title:
--   Sphere Odd Degree: induced On RP comp proj
-- statement:
--   Commutativity of the square defining the descended map, as continuous maps.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L252-L258
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L252-L258

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_comp_proj
  {n : ℕ}
  (f : C(Sphere n, Sphere n))
  (hf : IsOddMap f) :
  (inducedOnRP f hf).comp (proj n) = (proj n).comp f := by sorry
