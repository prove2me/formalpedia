-- Prove2me | solution 2 for FactorialHypergraph.filter_prime_Icc_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:53:06.504563+00:00
-- url     : https://prove2.me/submissions/10f8f561-975b-4db0-a83b-6f572b5cab08

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem solution (N : ℕ) :
    (Finset.Icc 1 N).filter (fun n => Nat.Prime n) = primesLE N := by
  ext x
  simp only [primesLE, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
  · rintro ⟨h1, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩

