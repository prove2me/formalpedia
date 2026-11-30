-- Prove2me | Theorems.hex_31.hex_79.Thm_SphereOddDegree_IsOddMap_map_antipodal
-- name    : SphereOddDegree.IsOddMap.map_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:10.64243+00:00
-- url     : https://prove2.me/theorems/317903e3-7aa5-4dde-848e-d6ecb344e652
-- title:
--   Is Odd Map: map antipodal
-- statement:
--   Pointwise commutation of an odd map with the bundled antipodal map:
--   `f (antipodal n x) = antipodal n (f x)`. This is the definition `IsOddMap`
--   restated through the bundled `antipodal n` map, convenient for `rw`/`simp` when
--   the surrounding context is phrased with `antipodal n` rather than raw negation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L151-L154
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L151-L154

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.IsOddMap.map_antipodal
    {n : ℕ} {f : C(Sphere n, Sphere n)} (hf : IsOddMap f) (x : Sphere n) :
    f (antipodal n x) = antipodal n (f x) := by sorry
