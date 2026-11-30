-- Prove2me | solution 1 for Scott1980.Neighborhood.isomorphic_of_trianglelefteq_both
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:34:55.761051+00:00
-- url     : https://prove2.me/submissions/4b8d27d7-00d0-4932-8f81-61786e32c10c

import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_80.hex_b0.Def_Scott1980_Neighborhood_Exercise628
import Theorems.hex_fe.hex_0f.Thm_Scott1980_Neighborhood_Trianglelefteq_elementEmbedding
import Theorems.hex_07.hex_b8.Thm_Scott1980_Neighborhood_orderIso_of_embeddings

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution [Finite D.Element] [Finite E.Element]
    (h₁ : D ⊴ E) (h₂ : E ⊴ D) : D ≅ᴰ E := by
  obtain ⟨f⟩ := h₁.elementEmbedding
  obtain ⟨g⟩ := h₂.elementEmbedding
  exact orderIso_of_embeddings f g
end Scott1980.Neighborhood
