-- Prove2me | Theorems.hex_2e.hex_6e.Thm_SphereOddDegree_proj_preimage_singleton_eq_iff
-- name    : SphereOddDegree.proj_preimage_singleton_eq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:40.906549+00:00
-- url     : https://prove2.me/theorems/2e6e45fb-ad7b-4f83-ba0f-5fa0044e9566
-- title:
--   Sphere Odd Degree: proj preimage singleton eq iff
-- statement:
--   Fiber extensionality for `proj n`: two fibers coincide iff their base points
--   in `RP n` are equal. (One direction is `congrArg`; the other uses surjectivity of
--   `proj n`.)
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L473-L478
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L473-L478

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_preimage_singleton_eq_iff {n : ℕ} {q₁ q₂ : RP n} :
    proj n ⁻¹' {q₁} = proj n ⁻¹' {q₂} ↔ q₁ = q₂ := by sorry
