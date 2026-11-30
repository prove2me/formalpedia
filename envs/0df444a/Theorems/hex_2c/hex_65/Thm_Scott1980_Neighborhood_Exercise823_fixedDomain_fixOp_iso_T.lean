-- Prove2me | Theorems.hex_2c.hex_65.Thm_Scott1980_Neighborhood_Exercise823_fixedDomain_fixOp_iso_T
-- name    : Scott1980.Neighborhood.Exercise823.fixedDomain_fixOp_iso_T
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:07:20.641953+00:00
-- url     : https://prove2.me/theorems/2c655309-6622-5f7f-8a4d-d5e99508cd14
-- title:
--   Exercise823: fixed Domain fix Op iso T
-- statement:
--   **Exercise 8.23, Claim 2 (the domain equation).** Given any correspondence `T` (bundling, for
--   each map, a type and a domain over it) with `Fix(t(a)) ≅ T(a)` for every finitary projection `a`
--   (Scott's hypothesis `D_{t(a)} ≅ T(D_a)`), substituting the *exact* fixed point `a := ‖t‖` and using
--   `tOp_fixOp` gives `Fix(‖t‖) ≅ T(‖t‖)` unconditionally — no colimit/continuity argument needed,
--   since `‖t‖` solves the equation on the nose rather than merely in the limit.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L275-L281
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L275-L281

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6
open Scott1980.Neighborhood.Exercise823
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise823.fixedDomain_fixOp_iso_T (t : ApproximableMap (funSpace E E) (funSpace E E))
    (ht : ∀ a, IsFinitaryProjection a → IsFinitaryProjection (tOp t a))
    (T : ApproximableMap E E → Σ β : Type, NeighborhoodSystem β)
    (hT : ∀ a, IsFinitaryProjection a → Nonempty (Fix (tOp t a) ≃o (T a).2.Element)) :
    Nonempty (Fix (fixOp t) ≃o (T (fixOp t)).2.Element) := by sorry
