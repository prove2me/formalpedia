-- Prove2me | solution 1 for LefebvreLemmas.comb_four_mul_card_edgeFinset_le_sq_of_cliqueFree_three
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:28:28.810263+00:00
-- url     : https://prove2.me/submissions/d8d9db6a-c247-43dc-9e34-d8e4f90195a3

import Mathlib

set_option autoImplicit false
theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    4 * G.edgeFinset.card ≤ n ^ 2 := by
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) hG
  have hm : (n % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (Nat.mod_lt n (by decide))
  norm_num [Fintype.card_fin, hm] at h
  omega
