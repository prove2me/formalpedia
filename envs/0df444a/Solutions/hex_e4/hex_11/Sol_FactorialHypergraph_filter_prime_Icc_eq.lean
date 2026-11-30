-- Prove2me | solution 1 for FactorialHypergraph.filter_prime_Icc_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:16:27.141006+00:00
-- url     : https://prove2.me/submissions/02a407f2-81e6-4345-8396-c1a01943cd34

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    (Finset.Icc 1 N).filter (fun n => Nat.Prime n) = primesLE N := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_primesLE]
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h2, h3⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le.trans' (by norm_num), h1⟩, h2⟩
end FactorialHypergraph
