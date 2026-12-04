-- Prove2me | solution 1 for LefebvreLemmas.graph_mantel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:50:11.471206+00:00
-- url     : https://prove2.me/submissions/9cca66f0-d801-452f-9df4-bf1fdc8ad683

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) hG
  have hz : ((Fintype.card V % 2).choose 2) = 0 := Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
  dsimp only at h
  rw [hz] at h
  norm_num at h
  omega
