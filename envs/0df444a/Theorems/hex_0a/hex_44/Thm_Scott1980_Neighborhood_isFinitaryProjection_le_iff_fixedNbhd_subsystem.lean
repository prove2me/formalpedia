-- Prove2me | Theorems.hex_0a.hex_44.Thm_Scott1980_Neighborhood_isFinitaryProjection_le_iff_fixedNbhd_subsystem
-- name    : Scott1980.Neighborhood.isFinitaryProjection_le_iff_fixedNbhd_subsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:53:20.715477+00:00
-- url     : https://prove2.me/theorems/0a4427e0-77ba-501f-bff1-2242d49ade8d
-- title:
--   Neighborhood: is Finitary Projection le iff fixed Nbhd subsystem
-- statement:
--   **Exercise 8.16, Part 1 (Scott 1981, PRG-19).** For finitary projections `a, b : E → E`,
--   `a ≤ b ↔ D_a ◁ D_b` where `D_a := fixedNbhd a = {X ∈ E ∣ X a X}` (Theorem 8.5's subdomain). This is
--   exactly Theorem 8.6(a)'s order-isomorphism `finitaryProjectionSubsystemEquiv`, restricted from
--   `sub`-fixed points to finitary projections via `sub_eq_self_iff_isFinitaryProjection`, and fills the
--   gap Scott leaves at the end of the proof of Theorem 8.6.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise816.lean#L56-L71
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise816.lean#L56-L71

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_74.hex_44.Def_Scott1980_Neighborhood_Theorem88m
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.isFinitaryProjection_le_iff_fixedNbhd_subsystem {a b : ApproximableMap E E}
    (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b) :
    a ≤ b ↔ fixedNbhd a ◁ fixedNbhd b := by sorry
