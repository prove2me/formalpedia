-- Prove2me | Theorems.hex_22.hex_10.Thm_Scott1980_Neighborhood_sumToProdT_comp_condSum_le
-- name    : Scott1980.Neighborhood.sumToProdT_comp_condSum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:51:33.313287+00:00
-- url     : https://prove2.me/theorems/221097f6-0007-5966-a2f7-be6dd118b655
-- title:
--   Neighborhood: sum To Prod T comp cond Sum le
-- statement:
--   **`sumToProdT ∘ condSum ≤ I`.** Case-split `t : T` into `⊥ / true / false`
--   (`TD_trichotomy`); `condSum(t,x,y)` reduces to a concrete sum element (`⊥`, `in₀ x`, or `in₁ y`)
--   whose image under `sumToProdT` is read off via the round-trips
--   `outMap₀_comp_inMap₀`/`outMap₁_comp_inMap₀` (and their mirror images) together with the tag bounds
--   `which_inMap₀_le_trueElt`/`which_inMap₁_le_falseElt`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L395-L426
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L395-L426

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α : Type u} {E : NeighborhoodSystem α} (hE : ∀ X, E.mem X → X.Nonempty)

theorem Scott1980.Neighborhood.sumToProdT_comp_condSum_le :
    (sumToProdT hE).comp (condSum E E hE hE) ≤ idMap (prod TD (prod E E)) := by sorry
