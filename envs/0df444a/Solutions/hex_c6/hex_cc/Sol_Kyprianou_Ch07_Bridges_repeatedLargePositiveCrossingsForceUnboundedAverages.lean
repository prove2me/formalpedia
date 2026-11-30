-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.repeatedLargePositiveCrossingsForceUnboundedAverages
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:13:38.866526+00:00
-- url     : https://prove2.me/submissions/6eecd046-08e6-45fc-81ac-9e823cf752c1

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open Filter
open scoped BigOperators Topology
set_option autoImplicit false

theorem solution (x : Nat → Real)
    (hN : Tendsto (fun n : Nat => (n:Real)⁻¹ *
      ∑ k ∈ Finset.range n,max 0 (-x k)) atTop atTop)
    (hCross : ∀ N : Nat, ∃ n≥N, 0<x n ∧
      (∑ k ∈ Finset.range n,max 0 (-x k))≤x n/2) :
    ∀ B : Real, ∀ N : Nat, ∃ n≥N,
      B < (n:Real)⁻¹ * ∑ k ∈ Finset.range n,x k := by
  intro B N
  let C := max B 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : B < C := by dsimp [C]; linarith [le_max_left B 0]
  obtain ⟨L,hL⟩ := eventually_atTop.1 (tendsto_atTop.1 hN (2*C))
  obtain ⟨n,hn,hx,hcross⟩ := hCross (max (max L N) 1)
  have hnL : L≤n := (le_max_left L N).trans ((le_max_left _ _).trans hn)
  have hnN : N≤n := (le_max_right L N).trans ((le_max_left _ _).trans hn)
  have hn1 : 1≤n := (le_max_right _ _).trans hn
  have hnr : (1:Real)≤(n:Real) := by exact_mod_cast hn1
  have hnp : 0<(n:Real) := by linarith
  let T := ∑ k ∈ Finset.range n,max 0 (-x k)
  have hbound : 2*C*(n:Real)≤T := by
    have hh := hL n hnL
    change 2*C≤(n:Real)⁻¹*T at hh
    rw [← div_eq_inv_mul] at hh
    exact (le_div_iff₀ hnp).1 hh
  have hSigned : -T≤∑ k ∈ Finset.range n,x k := by
    dsimp [T]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ => neg_le.mp (le_max_right 0 (-x k))
  have hsum : T≤∑ k ∈ Finset.range (n+1),x k := by
    rw [Finset.sum_range_succ]
    change T≤x n/2 at hcross
    linarith
  refine ⟨n+1,by omega,?_⟩
  rw [← div_eq_inv_mul]
  apply (lt_div_iff₀ (by positivity : 0<((n+1:Nat):Real))).2
  push_cast
  have h2 : C*((n:Real)+1)≤2*C*(n:Real) := by nlinarith
  exact (mul_lt_mul_of_pos_right hBC (by positivity)).trans_le (h2.trans (hbound.trans hsum))
