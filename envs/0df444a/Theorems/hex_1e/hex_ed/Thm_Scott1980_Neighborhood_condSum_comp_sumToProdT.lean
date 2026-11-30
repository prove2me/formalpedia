-- Prove2me | Theorems.hex_1e.hex_ed.Thm_Scott1980_Neighborhood_condSum_comp_sumToProdT
-- name    : Scott1980.Neighborhood.condSum_comp_sumToProdT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:51:31.343025+00:00
-- url     : https://prove2.me/theorems/1eed61a5-4ecd-5493-9992-c60bfc424dac
-- title:
--   Neighborhood: cond Sum comp sum To Prod T
-- statement:
--   **`condSum ∘ sumToProdT = I`.** Scott's identity `cond_which`, transported through
--   `condSumEmb`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L382-L388
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L382-L388

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α : Type u} {E : NeighborhoodSystem α} (hE : ∀ X, E.mem X → X.Nonempty)

theorem Scott1980.Neighborhood.condSum_comp_sumToProdT :
    (condSum E E hE hE).comp (sumToProdT hE) = idMap (sum E E hE hE) := by sorry
