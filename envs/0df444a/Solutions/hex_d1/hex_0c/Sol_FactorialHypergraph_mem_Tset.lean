-- Prove2me | solution 1 for FactorialHypergraph.mem_Tset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:36:13.145887+00:00
-- url     : https://prove2.me/submissions/0794fd0a-b633-4f03-8fbd-3406116a3219

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L m a t : ℕ} (hm : 0 < m) :
    t ∈ Tset L m a ↔ (1 ≤ a + m * t ∧ a + m * t ≤ L) := by
  constructor
  · intro ht; exact (Finset.mem_filter.mp ht).2
  · intro ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ht⟩
    have : t ≤ m * t := Nat.le_mul_of_pos_left t hm
    omega
end FactorialHypergraph
