-- Prove2me | solution 1 for AbelianRamsey.split_trailing_true
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:23:28.853054+00:00
-- url     : https://prove2.me/submissions/230b6ac0-39af-4f96-aedf-bed0ad2c1690

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E
import Theorems.hex_56.hex_b7.Thm_AbelianRamsey_split_leading_true

open AbelianRamsey

theorem solution (u : List Bool) (hmem : false ∈ u) :
    ∃ pre s, u = pre ++ [false] ++ List.replicate s true := by
  have hrev : false ∈ u.reverse := List.mem_reverse.mpr hmem
  rcases split_leading_true u.reverse hrev with ⟨s, rest, heq⟩
  have h2 : u = (List.replicate s true ++ [false] ++ rest).reverse := by
    rw [← heq, List.reverse_reverse]
  rw [List.reverse_append, List.reverse_append, List.reverse_replicate] at h2
  exact ⟨rest.reverse, s, by simpa [List.append_assoc] using h2⟩
