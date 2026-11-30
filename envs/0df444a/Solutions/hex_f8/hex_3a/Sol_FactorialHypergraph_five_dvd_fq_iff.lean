-- Prove2me | solution 1 for FactorialHypergraph.five_dvd_fq_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:32:27.481229+00:00
-- url     : https://prove2.me/submissions/b4e65dea-04df-4f1b-8a1d-890dde43049b

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (i : ℕ) : 5 ∣ fq i ↔ i % 5 = 1 := by
  constructor
  · intro h
    have h0 : ((fq i : ℕ) : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [fq] at h0
    push_cast at h0
    have hx : ((i : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) := by
      revert h0
      generalize ((i : ℕ) : ZMod 5) = x
      revert x
      decide
    have := (ZMod.natCast_eq_natCast_iff' i 1 5).mp hx
    simpa using this
  · intro h
    have hx : ((i : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) :=
      (ZMod.natCast_eq_natCast_iff' i 1 5).mpr (by simp [h])
    have h0 : ((fq i : ℕ) : ZMod 5) = 0 := by
      rw [fq]
      push_cast
      rw [hx]
      decide
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
end FactorialHypergraph
