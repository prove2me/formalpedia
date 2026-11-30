-- Prove2me | solution 1 for FactorialHypergraph.card_filter_mod_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:36:51.269185+00:00
-- url     : https://prove2.me/submissions/1d2b6134-ff0f-4684-bb5d-ba9196b3f9a7

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (M N r : ℕ) :
    ((Finset.Icc 1 N).filter (fun i => i % M = r)).card ≤ N / M + 1 := by
  classical
  have h : ((Finset.Icc 1 N).filter (fun i => i % M = r)).card ≤ (Finset.Icc 0 (N / M)).card := by
    apply Finset.card_le_card_of_injOn (fun i => i / M)
    · intro i hi
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Icc] at hi
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Nat.zero_le _, Nat.div_le_div_right hi.1.2⟩
    · intro i hi j hj hij
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Icc] at hi hj
      have h1 := Nat.div_add_mod i M
      have h2 := Nat.div_add_mod j M
      rw [hi.2] at h1
      rw [hj.2] at h2
      simp only at hij
      rw [hij] at h1
      omega
  simpa [Nat.card_Icc] using h
end FactorialHypergraph
