-- Prove2me | solution 3 for FRI_domain_zero_eq_D0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:43:49.849646+00:00
-- url     : https://prove2.me/submissions/83ebb320-811f-4b78-af81-2c220836cc0a

import Definitions.hex_5a.hex_4a.Def_SimpleRbrFri_Core
import Definitions.hex_31.hex_c2.Def_SimpleRbrFri_State
set_option autoImplicit true
variable {F : Type*} [Field F] [DecidableEq F]
theorem solution (P : FRIParameters F) : FRI_domain P 0 = P.D_0 := by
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
  | (try unfold FRI_domain; try unfold P.D_0; first | rfl | ring | abel | norm_num | simp_all | grind)
