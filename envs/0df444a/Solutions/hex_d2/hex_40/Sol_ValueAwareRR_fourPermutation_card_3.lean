-- Prove2me | solution 3 for ValueAwareRR.fourPermutation_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:17:11.755727+00:00
-- url     : https://prove2.me/submissions/56600431-aca0-4587-92da-86ab01ebe6bc

import Mathlib
import Definitions.hex_ab.hex_54.Def_ValueAwareRR_ProxyCounterexample
set_option autoImplicit true
open ValueAwareRR
theorem solution : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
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
  | (try unfold Fintype.card; try unfold Equiv.Perm; first | rfl | omega | ring | norm_num | simp_all | grind)
