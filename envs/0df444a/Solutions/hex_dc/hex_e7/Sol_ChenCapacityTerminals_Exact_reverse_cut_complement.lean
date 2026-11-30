-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.reverse_cut_complement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:26:57.089922+00:00
-- url     : https://prove2.me/submissions/14c6983f-5e8a-4730-9935-b260e313f610

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem solution (G : Network) (hG : G.Valid) (Y : Finset ℕ) :
    cut (reverseNetwork G) Y = cut G (G.vertices \ Y) := by
  unfold cut weight reverseNetwork
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  have h := hG e he
  simp only [Function.comp_apply, Finset.mem_sdiff]
  by_cases h1 : e.head ∈ Y <;> by_cases h2 : e.tail ∈ Y <;> simp [h1, h2, h.1, h.2.1]
