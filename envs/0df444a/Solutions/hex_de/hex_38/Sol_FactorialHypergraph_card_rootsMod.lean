-- Prove2me | solution 1 for FactorialHypergraph.card_rootsMod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:36.869144+00:00
-- url     : https://prove2.me/submissions/ba92a688-486d-4ed8-ad90-4ce4c2851ab7

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((rootsMod p).card : ℤ) = legendreSym p 5 + 1 := by
  classical
  have hp' : Nat.Prime p := Fact.out
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp hd)
    simpa using h
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    apply h2
    have h' : (2 : ZMod p) * 2 = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h'' <;> exact h''
  have key : ∀ x : ZMod p, (x ^ 2 + 3 * x + 1 = 0 ↔ (2 * x + 3) ^ 2 = 5) := by
    intro x
    constructor
    · intro h; linear_combination 4 * h
    · intro h
      have h0 : (4 : ZMod p) * (x ^ 2 + 3 * x + 1) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h0).resolve_left h4
  have hbij : (rootsMod p).card = ({x : ZMod p | x ^ 2 = 5}.toFinset).card := by
    apply Finset.card_bij (fun x _ => 2 * x + 3)
    · intro x hx
      simp only [rootsMod, Finset.mem_filter] at hx
      simpa [Set.mem_toFinset] using (key x).mp hx.2
    · intro x _ y _ hxy
      have h : (2 : ZMod p) * x = 2 * y := by linear_combination hxy
      exact mul_left_cancel₀ h2 h
    · intro y hy
      simp only [Set.mem_toFinset, Set.mem_setOf_eq] at hy
      refine ⟨(y - 3) / 2, ?_, ?_⟩
      · simp only [rootsMod, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [key, mul_div_cancel₀ _ h2]
        simpa using hy
      · rw [mul_div_cancel₀ _ h2]; ring
  rw [hbij]
  have hq := quadraticChar_card_sqrts hchar (5 : ZMod p)
  rw [hq, legendreSym]
  norm_num
end FactorialHypergraph
