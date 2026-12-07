-- Prove2me | solution 2 for FRI_domain_zero_eq_D0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:17:07.971481+00:00
-- url     : https://prove2.me/submissions/f3a81b86-b74e-4203-9769-6d9479a2bd30

import Definitions.hex_5a.hex_4a.Def_SimpleRbrFri_Core
import Definitions.hex_31.hex_c2.Def_SimpleRbrFri_State
set_option autoImplicit true
variable {F : Type*} [Field F] [DecidableEq F]
theorem solution (P : FRIParameters F) : FRI_domain P 0 = P.D_0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
