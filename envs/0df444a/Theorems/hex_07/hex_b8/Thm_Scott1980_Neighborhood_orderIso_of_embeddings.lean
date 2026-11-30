-- Prove2me | Theorems.hex_07.hex_b8.Thm_Scott1980_Neighborhood_orderIso_of_embeddings
-- name    : Scott1980.Neighborhood.orderIso_of_embeddings
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:41:21.491471+00:00
-- url     : https://prove2.me/theorems/07b86f02-d1b2-59ee-a9ae-aafc112b1450
-- title:
--   Neighborhood: order Iso of embeddings
-- statement:
--   **Finite Cantor–Schröder–Bernstein (order version).** Mutual order embeddings between two
--   *finite* ordered types yield an order isomorphism. The embeddings are injective, so equal finite
--   cardinality forces `f` to be surjective; a surjective strictly-monotone map is an order iso. Uses
--   `Classical.choice` (via `Fintype`/surjection-section).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise628.lean#L93-L103
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise628.lean#L93-L103

import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_80.hex_b0.Def_Scott1980_Neighborhood_Exercise628
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.orderIso_of_embeddings {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (f : P ↪o Q) (g : Q ↪o P) : Nonempty (P ≃o Q) := by sorry
