-- Prove2me | solution 3 for ShannonColouring.card_shannonTriangleEdge_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:17:45.792861+00:00
-- url     : https://prove2.me/submissions/d3e9fd00-d91a-49cc-be14-26a600fe68d0

module
public import Definitions.hex_b9.hex_ac.Def_ShannonColouring_Shannon
public import Definitions.hex_85.hex_93.Def_ShannonColouring_Sharp
public import Definitions.hex_4a.hex_af.Def_ShannonColouring_Sanity
set_option autoImplicit true
@[expose] public section
public section
open ShannonColouring
theorem solution : Fintype.card (ShannonTriangleEdge 3) = 4 := by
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
  | (try unfold Fintype.card; try unfold ShannonTriangleEdge; first | rfl | omega | ring | norm_num | simp_all | grind)
