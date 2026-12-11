-- Prove2me | solution 1 for HigherDimSparseRulers.marginal_sum_domination
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:40:49.14579+00:00
-- url     : https://prove2.me/submissions/29855984-9659-42de-8e89-70c6936a8bc0

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution (n : Nat) (g : Nat → Nat)
    (hg : ∀ i, i < n → 1 ≤ g i) :
    n ≤ (List.range n).foldl (fun acc i => acc + g i) 0 := by
  suffices h : ∀ (k acc : Nat), (∀ i, i < k → 1 ≤ g i) →
      acc + k ≤ (List.range k).foldl (fun a i => a + g i) acc by
    simpa using h n 0 hg
  intro k
  induction k with
  | zero => intro acc _; simp
  | succ m ih =>
    intro acc hgm
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih acc (fun i hi => hgm i (Nat.lt_succ_of_lt hi))
    have hlast := hgm m (Nat.lt_succ_self m)
    omega
