-- Prove2me | solution 3 for Psi.drop_a_block
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:20:07.961419+00:00
-- url     : https://prove2.me/submissions/00de561d-d1c1-4ce3-abe8-f2dcdca14ffe

import Definitions.hex_fd.hex_f5.Def_RequestProject_Psi_Forward
import Definitions.hex_5d.hex_d4.Def_RequestProject_Psi_Inverse
set_option autoImplicit true
open Psi
theorem solution (a b : ℕ) (w' : List Bool) :
    (List.replicate a false ++ List.replicate b true ++ false :: w').drop a
      = List.replicate b true ++ false :: w' := by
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
