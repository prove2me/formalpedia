-- Prove2me | Theorems.hex_38.hex_b7.Thm_SphereOddDegree_inducedOnRP_id
-- name    : SphereOddDegree.inducedOnRP_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:33.758399+00:00
-- url     : https://prove2.me/theorems/38b7184b-b1b3-5d0e-9d91-c5946bb3e334
-- title:
--   Sphere Odd Degree: induced On RP id
-- statement:
--   The descent of the identity odd map is the identity on `RP n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L288-L294
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L288-L294

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_04.hex_f8.Thm_SphereOddDegree_isOddMap_id

set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_id (n : ℕ) :
    inducedOnRP (ContinuousMap.id (Sphere n)) (isOddMap_id n)
      = ContinuousMap.id (RP n) := by sorry
