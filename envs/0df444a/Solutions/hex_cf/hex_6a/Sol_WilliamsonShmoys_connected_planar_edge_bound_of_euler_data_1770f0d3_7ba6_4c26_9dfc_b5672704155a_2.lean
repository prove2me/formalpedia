-- Prove2me | solution 2 for WilliamsonShmoys.connected_planar_edge_bound_of_euler_data_1770f0d3_7ba6_4c26_9dfc_b5672704155a
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:50.333485+00:00
-- url     : https://prove2.me/submissions/5dbd7c49-d350-4392-ab2c-888ffafab8cc

import Mathlib

set_option autoImplicit false
theorem solution {V : Type} [Fintype V] (K : SimpleGraph V) (F : ℕ) (heuler : Fintype.card V + F = K.edgeSet.ncard + 2) (hfaces : 3 * F ≤ 2 * K.edgeSet.ncard) : K.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by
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
