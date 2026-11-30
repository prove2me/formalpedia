-- Prove2me | solution 1 for FactorialHypergraph.mem_V
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:33:26.429363+00:00
-- url     : https://prove2.me/submissions/f8c30977-a27d-4671-b1f0-1f6e51012870

import Mathlib
import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L k : ℕ} : k ∈ V L ↔ 2 ≤ k ∧ k ≤ L := by
  simp [V, Finset.mem_Icc]
end FactorialHypergraph
