-- Prove2me | Theorems.hex_0c.hex_a5.Thm_VHC_gnd_independent_delete_correct
-- name    : VHC.gnd_independent_delete_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T02:20:59.824805+00:00
-- url     : https://prove2.me/theorems/0ca5446f-632e-5d49-a2cc-e552ae04aaaa
-- title:
--   Correctness of the generalized node deletion reduction to independent-set member deletion
-- statement:
--   Complement the original graph and join it to an independent set of size l. The distinguished vertex on the new side belongs to a maximum independent set after deleting up to k vertices exactly when up to k original deletions destroy every clique larger than l. The map also handles a zero threshold, repeated vertex labels, edges outside the vertex list, and looped inputs.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, proof of Theorem 8 (arXiv:1811.05438). Semantic correctness for the mission definitions GNodeDeletion and ISMemberDelete.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open CookPvsNP VHC

namespace VHC
theorem gnd_independent_delete_correct : ∀ (V : List ℕ) (E : List (ℕ × ℕ)) (k l : ℕ),
  GNodeDeletion (V,E,k,l) ↔ ISMemberDelete
    (if E.all (fun e => decide (e.1≠e.2)) then
       if l=0 then (if V.toFinset.card≤k then ([0],[],0,0) else ([],[],0,0))
       else let offset := V.sum+1
            let T := List.range' offset l
            let comp := (V.product V).filter (fun (a,b) => a≠b ∧ (a,b)∉E ∧ (b,a)∉E)
            (V++T,comp ++ V.product T,k,offset)
     else ([],[],0,0)) := by sorry
end VHC
