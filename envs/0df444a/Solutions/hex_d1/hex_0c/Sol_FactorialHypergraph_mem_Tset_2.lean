-- Prove2me | solution 2 for FactorialHypergraph.mem_Tset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:53:13.020102+00:00
-- url     : https://prove2.me/submissions/a9d1d18f-4e3d-40cc-a9c7-3b9b32de3e25

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution {L m a t : ℕ} (hm : 0 < m) :
    t ∈ Tset L m a ↔ (1 ≤ a + m * t ∧ a + m * t ≤ L) := by
  simp only [Tset, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have : t ≤ m * t := Nat.le_mul_of_pos_left t hm
    omega

