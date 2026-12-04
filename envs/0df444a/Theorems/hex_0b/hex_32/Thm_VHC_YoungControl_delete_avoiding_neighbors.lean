-- Prove2me | Theorems.hex_0b.hex_32.Thm_VHC_YoungControl_delete_avoiding_neighbors
-- name    : VHC.YoungControl.delete_avoiding_neighbors
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:14:58.400653+00:00
-- url     : https://prove2.me/theorems/0b32efa8-fa4a-56cf-89f8-032d6c1aaaaa
-- title:
--   Restoring the preferred vertex after independent-set control by deletion
-- statement:
--   Independent-Set-Member-Delete is equivalent to the existence of a legal deletion after which some maximum independent set avoids all original neighbors of the designated vertex. This remains valid when the deletion removes the designated vertex itself.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, Theorems 9 and 10, https://arxiv.org/abs/1811.05438. This implementation adds explicit ballot-balance and neighbor-test candidates, private singleton tests, and cyclic padding.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open VHC Finset

theorem VHC.YoungControl.delete_avoiding_neighbors (V : List ℕ) (E : List (ℕ × ℕ)) (k v : ℕ) :
    ISMemberDelete (V,E,k,v) ↔ Loopless E ∧ v ∈ V ∧
      ∃ W : Finset ℕ, W ⊆ V.toFinset ∧ W.card ≤ k ∧ ∃ I,
        IsIndependent (V.toFinset \ W) E I ∧
        (∀ u ∈ I, (v,u) ∉ E ∧ (u,v) ∉ E) ∧
        ∀ J, IsIndependent (V.toFinset \ W) E J → J.card ≤ I.card := by sorry
