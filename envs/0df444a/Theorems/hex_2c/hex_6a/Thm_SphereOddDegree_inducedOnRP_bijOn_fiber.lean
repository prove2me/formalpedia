-- Prove2me | Theorems.hex_2c.hex_6a.Thm_SphereOddDegree_inducedOnRP_bijOn_fiber
-- name    : SphereOddDegree.inducedOnRP_bijOn_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:42:48.673902+00:00
-- url     : https://prove2.me/theorems/2c6acd64-0888-5447-8451-ac899330a1fe
-- title:
--   Sphere Odd Degree: induced On RP bij On fiber
-- statement:
--   The odd map `f` restricts to a *bijection* between the two-element fibers of
--   the double cover: it maps the fiber over `q` bijectively onto the fiber over the
--   descended image `inducedOnRP f hf q`. This packages `inducedOnRP_mapsTo_fiber`,
--   `inducedOnRP_injOn_fiber`, and `inducedOnRP_image_fiber` into a single
--   `Set.BijOn`, the fiberwise statement that `inducedOnRP f hf` is a map of the
--   canonical double cover.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L549-L554
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L549-L554

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_bijOn_fiber {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (q : RP n) :
    Set.BijOn f (proj n ⁻¹' {q}) (proj n ⁻¹' {inducedOnRP f hf q}) := by sorry
