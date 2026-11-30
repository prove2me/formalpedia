-- Prove2me | Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
-- name    : SphereOddDegree.RP.hom_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:45:47.296183+00:00
-- url     : https://prove2.me/theorems/3da17834-55b9-4840-a3dc-73beaf5aad8c
-- title:
--   RP: hom ext
-- statement:
--   Extensionality for continuous maps out of `RP n`: two continuous maps are
--   equal if they agree on all representatives `proj n x`. Tagged `@[ext]`, so the
--   `ext` tactic reduces a goal `f = g` between maps `C(RP n, β)` directly to the
--   goal `f (proj n x) = g (proj n x)` on a representative `x : Sphere n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L170-L173
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L170-L173

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.RP.hom_ext {n : ℕ} {β : Type*} [TopologicalSpace β]
    {f g : C(RP n, β)} (h : ∀ x : Sphere n, f (proj n x) = g (proj n x)) :
    f = g := by sorry
