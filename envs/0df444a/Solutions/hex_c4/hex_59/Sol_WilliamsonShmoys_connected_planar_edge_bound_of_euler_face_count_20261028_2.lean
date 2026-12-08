-- Prove2me | solution 2 for WilliamsonShmoys.connected_planar_edge_bound_of_euler_face_count_20261028
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:17:18.496707+00:00
-- url     : https://prove2.me/submissions/23128700-edfb-42f9-bb61-e1bef7b262a8

import Mathlib

set_option autoImplicit false
theorem solution {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (F : ℕ)
    (hEuler : Fintype.card V + F = G.edgeSet.ncard + 2)
    (hFaces : 3 * F ≤ 2 * G.edgeSet.ncard) :
    G.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by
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
