-- Prove2me | solution 2 for Psi.drop_a_block
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:20:35.068106+00:00
-- url     : https://prove2.me/submissions/c45de974-5718-4534-af65-3a21c2708812

import Definitions.hex_fd.hex_f5.Def_RequestProject_Psi_Forward
import Definitions.hex_5d.hex_d4.Def_RequestProject_Psi_Inverse
set_option autoImplicit true
open Psi
theorem solution (a b : ℕ) (w' : List Bool) :
    (List.replicate a false ++ List.replicate b true ++ false :: w').drop a
      = List.replicate b true ++ false :: w' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
