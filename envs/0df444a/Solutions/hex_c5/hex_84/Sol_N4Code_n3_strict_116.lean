-- Prove2me | solution 1 for N4Code.n3_strict_116
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:16.708752+00:00
-- url     : https://prove2.me/submissions/5980335f-c5a1-47cb-b968-46e481ab862d

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_45.hex_4d.Thm_N4Code_universalStrictBetter_of_dCode_le_lt

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution : UniversalStrictBetter code335 code116 :=
  universalStrictBetter_of_dCode_le_lt code116 code335 (by decide) (by decide)
end N4Code
