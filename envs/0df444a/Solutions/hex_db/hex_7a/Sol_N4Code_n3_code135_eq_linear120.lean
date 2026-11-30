-- Prove2me | solution 1 for N4Code.n3_code135_eq_linear120
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:30.539827+00:00
-- url     : https://prove2.me/submissions/0347541e-7803-469f-9e30-f8d2d0852509

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_f8.hex_27.Thm_N4Code_universalEqual_of_alpha_eq

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution : UniversalEqual code135 (linearCode 1 2 0) :=
  universalEqual_of_alpha_eq (by decide)
end N4Code
