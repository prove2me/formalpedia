-- Prove2me | Theorems.hex_2a.hex_e0.Thm_P2M_SphereOddDegree_singularHomology__punit_isZero_829b4b08f335
-- name    : P2M_SphereOddDegree_singularHomology__punit_isZero_829b4b08f335
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:41:04.893461+00:00
-- url     : https://prove2.me/theorems/2ae045de-e216-55dc-b370-9cde382ebb50
-- title:
--   P2 M Sphere Odd Degree singular Homology  punit is Zero 829b4b08f335: P2 M Sphere Odd Degree singular Homology  punit is Zero 829b4b08f335
-- statement:
--   For `n ≥ 1` the `n`-th integral singular homology of the one-point space
--   `PUnit` is the zero object (a point is totally disconnected).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L83-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L83-L86

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree

theorem P2M_SphereOddDegree_singularHomology__punit_isZero_829b4b08f335 {n : ℕ} (hn : n ≠ 0) :
    IsZero ((singularHomologyℤ n).obj (TopCat.of PUnit.{1})) := by sorry

alias «SphereOddDegree».«singularHomologyℤ_punit_isZero» := P2M_SphereOddDegree_singularHomology__punit_isZero_829b4b08f335
