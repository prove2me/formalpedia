-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.geom_collar_separates_ladder
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:24:28.579726+00:00
-- url     : https://prove2.me/submissions/4d6d63cf-4e15-414b-b334-79cba2c998ad

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9
import Theorems.hex_96.hex_52.Thm_Z2LgtPetzWilsonV2_walk_hits_column

open Z2LgtPetzWilsonV2

theorem solution (Lx w k : Nat)
    (hk1 : 1 ≤ k) (hk2 : k ≤ w)
    (path : List (Nat × Nat)) (hwalk : LadderWalk Lx path)
    (a c : Nat × Nat) (ha : path.head? = some a) (hc : path.getLast? = some c)
    (haA : a.1 = 0) (hcC : w + 1 ≤ c.1) :
    ∃ v ∈ path, v.1 = k ∧ inGeomCollar w v := by
  have h1 : a.1 ≤ k := by omega
  have h2 : k ≤ c.1 := by omega
  obtain ⟨v, hv, hvk⟩ := walk_hits_column Lx k path hwalk a c ha hc h1 h2
  exact ⟨v, hv, hvk, by unfold inGeomCollar; omega⟩
