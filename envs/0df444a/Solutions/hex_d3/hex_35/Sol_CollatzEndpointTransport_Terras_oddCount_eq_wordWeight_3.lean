-- Prove2me | solution 3 for CollatzEndpointTransport.Terras.oddCount_eq_wordWeight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:15.014415+00:00
-- url     : https://prove2.me/submissions/b141252b-2049-49ec-91d2-71df5d7bfb91

import Mathlib
import Definitions.hex_63.hex_30.Def_CollatzEndpointTransport_Common_TerrasParityBijection
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.Terras
theorem solution (H n : ℕ) :
    oddCount H n = wordWeight (parityVec H n) := by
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
  | (try unfold oddCount; try unfold wordWeight; try unfold parityVec; first | rfl | omega | ring | norm_num | simp_all | grind)
