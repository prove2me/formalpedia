-- Prove2me | solution 2 for WilliamsonShmoys_face_data_implies_edge_bound__p2m_c59fe07e_0bca_4d4e_9b09_8335007f2f58_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:22:28.071983+00:00
-- url     : https://prove2.me/submissions/e17bddd2-cc5a-41c8-b89f-1ee8942ab167

import Mathlib

set_option autoImplicit false
theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hdata : ∃ f : ℕ,
      (Fintype.card V : ℤ) - (K.edgeSet.ncard : ℤ) + (f : ℤ) = 2 ∧
      (3 : ℤ) * (f : ℤ) ≤ 2 * (K.edgeSet.ncard : ℤ)) :
    K.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
