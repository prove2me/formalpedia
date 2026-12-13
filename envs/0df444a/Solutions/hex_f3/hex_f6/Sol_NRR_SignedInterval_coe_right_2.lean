-- Prove2me | solution 2 for NRR.SignedInterval.coe_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:18.18648+00:00
-- url     : https://prove2.me/submissions/14ec3af4-5529-48f4-a211-73f35dc32c78

import Mathlib
import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval
theorem solution : ((right : SignedInterval) : ℝ) = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
