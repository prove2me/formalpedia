-- Prove2me | Theorems.hex_42.hex_fc.Thm_SphereOddDegree_proj_eq_of_antipodalRel
-- name    : SphereOddDegree.proj_eq_of_antipodalRel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:36:40.407865+00:00
-- url     : https://prove2.me/theorems/42fc34d1-b713-5ce4-9b87-142be2503604
-- title:
--   Sphere Odd Degree: proj eq of antipodal Rel
-- statement:
--   Equality in `RP n` follows from the antipodal relation upstairs.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L181-L186
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L181-L186

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_eq_of_antipodalRel
  {n : ℕ}
  {x y : Sphere n}
  (hxy : AntipodalRel x y) :
  proj n x = proj n y := by sorry
