-- Prove2me | solution 2 for WilliamsonShmoys.planar_face_count_edge_bound__p2m_fc2b2b43_eb78_414a_81c4_91d89c6ef026_a2__p2m_fc2b2b43_eb78_414a_81c4_91d89c6ef026_a3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:34.11596+00:00
-- url     : https://prove2.me/submissions/65437066-8a78-4a8b-9c2a-bc30d76d93bf

import Mathlib

set_option autoImplicit false
theorem solution {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (h : exists f : Nat, Fintype.card V + f = K.edgeSet.ncard + 2 /\ 3 * f = 2 * K.edgeSet.ncard) :
    3 * Fintype.card V <= K.edgeSet.ncard + 6 := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
