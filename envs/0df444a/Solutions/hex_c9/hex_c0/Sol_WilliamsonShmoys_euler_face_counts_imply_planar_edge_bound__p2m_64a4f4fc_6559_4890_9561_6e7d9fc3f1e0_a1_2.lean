-- Prove2me | solution 2 for WilliamsonShmoys.euler_face_counts_imply_planar_edge_bound__p2m_64a4f4fc_6559_4890_9561_6e7d9fc3f1e0_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:50.149192+00:00
-- url     : https://prove2.me/submissions/1dbaa9c3-2007-4867-883d-fce1f0c6d10d

import Mathlib

set_option autoImplicit false
theorem solution {V : Type} [Fintype V]
    (K : SimpleGraph V)
    (f : ℕ)
    (hEuler : Fintype.card V + f = K.edgeSet.ncard + 2)
    (hFaces : 3 * f = 2 * K.edgeSet.ncard) :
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
