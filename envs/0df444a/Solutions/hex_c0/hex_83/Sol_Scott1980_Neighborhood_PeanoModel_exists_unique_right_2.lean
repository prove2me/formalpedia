-- Prove2me | solution 2 for Scott1980.Neighborhood.PeanoModel.exists_unique_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:49:51.528527+00:00
-- url     : https://prove2.me/submissions/517f61ad-c64d-4d02-81f3-36200dfcd1b7

import Mathlib.Tactic
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
import Theorems.hex_21.hex_24.Thm_Scott1980_Neighborhood_PeanoModel_graph_zero_right
import Theorems.hex_5d.hex_45.Thm_Scott1980_Neighborhood_PeanoModel_graph_succ_right

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v
open Scott1980.Neighborhood.PeanoModel
variable {M : Type u} {N : Type v}
namespace Scott1980.Neighborhood.PeanoModel
theorem _root_.solution (P : PeanoModel M) (Q : PeanoModel N) (m : M) :
    ∃! n, Graph P Q m n := by
  refine P.induction {m | ∃! n, Graph P Q m n} ?_ ?_ m
  · exact ⟨Q.zero, Graph.base, fun k hk => graph_zero_right P Q hk⟩
  · rintro m' ⟨n', hn', huniq⟩
    refine ⟨Q.succ n', Graph.step hn', fun k hk => ?_⟩
    obtain ⟨n'', hn'', rfl⟩ := graph_succ_right P Q hk
    rw [huniq n'' hn'']
end Scott1980.Neighborhood.PeanoModel
