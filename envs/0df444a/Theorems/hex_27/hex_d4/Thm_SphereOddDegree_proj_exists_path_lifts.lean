-- Prove2me | Theorems.hex_27.hex_d4.Thm_SphereOddDegree_proj_exists_path_lifts
-- name    : SphereOddDegree.proj_exists_path_lifts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:54:17.097046+00:00
-- url     : https://prove2.me/theorems/27d42d16-9608-5f4a-b00b-0150ad992b49
-- title:
--   Sphere Odd Degree: proj exists path lifts
-- statement:
--   Every path `γ` in `RP n`, together with a lift `e` of its start point, lifts
--   to a path in `S^n` starting at `e`. This is the *existence* half of path lifting
--   for the double cover (the *uniqueness* half is `IsCoveringMap.eq_of_comp_eq`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L56-L59
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L56-L59

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.proj_exists_path_lifts (n : ℕ) (γ : C(unitInterval, RP n)) (e : Sphere n)
    (h : γ 0 = proj n e) :
    ∃ Γ : C(unitInterval, Sphere n), proj n ∘ Γ = γ ∧ Γ 0 = e := by sorry
