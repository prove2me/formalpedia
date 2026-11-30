-- Prove2me | solution 1 for Scott1980.Neighborhood.interList_subset_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:55:40.737581+00:00
-- url     : https://prove2.me/submissions/10bf152f-4441-44ec-a7b0-037497add1e3

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_6f.hex_68.Thm_Scott1980_Neighborhood_mem_interList

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution {base : Set β} {M : List (Set β)} : interList base M ⊆ base :=
  fun _ hz => (mem_interList.mp hz).1
end Scott1980.Neighborhood
