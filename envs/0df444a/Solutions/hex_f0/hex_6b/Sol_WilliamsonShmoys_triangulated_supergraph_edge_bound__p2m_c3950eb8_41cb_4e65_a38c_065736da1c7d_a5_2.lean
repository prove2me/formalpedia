-- Prove2me | solution 2 for WilliamsonShmoys.triangulated_supergraph_edge_bound__p2m_c3950eb8_41cb_4e65_a38c_065736da1c7d_a5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:20:30.217564+00:00
-- url     : https://prove2.me/submissions/002e204c-ba80-459f-88ee-66e3eb282edd

import Mathlib

set_option autoImplicit false
theorem solution {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard : 3 <= Fintype.card V)
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (f : Nat)
    (hsub : ∀ ⦃u v : V⦄, H.Adj u v → K.Adj u v)
    (hle : H.edgeFinset.card ≤ K.edgeFinset.card)
    (heuler : K.edgeFinset.card + 2 = Fintype.card V + f)
    (hfaces : 3 * f = 2 * K.edgeFinset.card) :
    H.edgeFinset.card + 6 ≤ 3 * Fintype.card V := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
