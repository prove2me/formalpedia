-- Prove2me | solution 3 for ShannonColouring.shannon_bound_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:19.655483+00:00
-- url     : https://prove2.me/submissions/6c329e89-1629-47c1-9c90-31b17c948aa6

module
public import Definitions.hex_b9.hex_ac.Def_ShannonColouring_Shannon
public import Definitions.hex_85.hex_93.Def_ShannonColouring_Sharp
public import Definitions.hex_4a.hex_af.Def_ShannonColouring_Sanity
set_option autoImplicit true
@[expose] public section
public section
open ShannonColouring
theorem solution : 3 * 2 / 2 = 3 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
