-- Prove2me | Theorems.hex_27.hex_c5.Thm_SphereOddDegree_inducedOnRP_image_fiber
-- name    : SphereOddDegree.inducedOnRP_image_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:48:37.903661+00:00
-- url     : https://prove2.me/theorems/27c54365-104d-5ec6-9d88-28ec2f5a2bdc
-- title:
--   Sphere Odd Degree: induced On RP image fiber
-- statement:
--   The image under the odd map `f` of the fiber over `proj n x` is exactly the
--   fiber over the descended image `inducedOnRP f hf (proj n x)`. Equivalently,
--   `f {x, -x} = {f x, -f x}`. This is the surjective-on-fibers half of the
--   statement that `f` restricts to a bijection between the two-element fibers.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L522-L525
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L522-L525

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_image_fiber {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (x : Sphere n) :
    f '' (proj n ⁻¹' {proj n x}) = proj n ⁻¹' {inducedOnRP f hf (proj n x)} := by sorry
