-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise215.botElt_ne_topElt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:23:10.669901+00:00
-- url     : https://prove2.me/submissions/10bf189a-4856-4efc-b31a-6493f5bad73f

import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_aa.hex_a0.Def_Scott1980_Neighborhood_Exercise215
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise215
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise215
theorem _root_.solution : botElt ≠ topElt := by
  intro h
  have htop : topElt.mem ∅ := ⟨O_mem_empty, subset_rfl⟩
  rw [← h, mem_botElt] at htop
  exact univ_ne_empty htop.symm
end Scott1980.Neighborhood.Exercise215
