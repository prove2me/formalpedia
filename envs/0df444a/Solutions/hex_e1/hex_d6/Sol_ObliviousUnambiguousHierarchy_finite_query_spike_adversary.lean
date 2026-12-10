-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.finite_query_spike_adversary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:43:06.577724+00:00
-- url     : https://prove2.me/submissions/b363da30-1a58-48db-8b5f-506cd38630e0

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E
import Theorems.hex_03.hex_f1.Thm_ObliviousUnambiguousHierarchy_allBitStrs_length
import Theorems.hex_3d.hex_77.Thm_ObliviousUnambiguousHierarchy_allBitStrs_mem_len
import Theorems.hex_95.hex_03.Thm_ObliviousUnambiguousHierarchy_allBitStrs_nodup
import Theorems.hex_a1.hex_5b.Thm_ObliviousUnambiguousHierarchy_exists_not_mem_of_nodup_lt

open ObliviousUnambiguousHierarchy

theorem solution (n : Nat) (Q : List BitStr) (hq : Q.length < 2 ^ n) :
    ∃ s : BitStr, s.length = n ∧ s ∉ Q ∧
      ∀ z ∈ Q, (fun _ : BitStr => false) z = (fun y => decide (y = s)) z := by
  have hlt : Q.length < (allBitStrs n).length := by rw [allBitStrs_length n]; exact hq
  rcases exists_not_mem_of_nodup_lt (allBitStrs n) Q (allBitStrs_nodup n) hlt with ⟨s, hsU, hsQ⟩
  refine ⟨s, allBitStrs_mem_len n s hsU, hsQ, ?_⟩
  intro z hz
  have hne : z ≠ s := fun heq => hsQ (heq ▸ hz)
  simp [hne]
