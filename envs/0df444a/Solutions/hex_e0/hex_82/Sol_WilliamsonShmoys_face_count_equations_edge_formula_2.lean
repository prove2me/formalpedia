-- Prove2me | solution 2 for WilliamsonShmoys.face_count_equations_edge_formula
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:03:08.119899+00:00
-- url     : https://prove2.me/submissions/a935b616-0f27-41ba-9f36-b971e29a60bb

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false
theorem solution
    {V : Type} [Fintype V] {L : SimpleGraph V}
    (f : ℕ)
    (hEuler : L.edgeSet.ncard + 2 = Fintype.card V + f)
    (hIncidence : 3 * f = 2 * L.edgeSet.ncard) :
    L.edgeSet.ncard + 6 = 3 * Fintype.card V := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold L.edgeSet.ncard; try unfold Fintype.card; first | rfl | omega | ring | norm_num | simp_all | grind)
