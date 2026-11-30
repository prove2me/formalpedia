-- Prove2me | solution 1 for N4Code.n3_class1_equiv_133
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:33.978269+00:00
-- url     : https://prove2.me/submissions/e4b57a4c-0a15-4d1f-ad7f-9131a5db8484

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_eb.hex_12.Thm_N4Code_equiv_1xx_of_counts
import Theorems.hex_cc.hex_ee.Thm_N4Code_n3_class1_types_133
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (h : ClassI C) (h1 : count C 1 = 1) (h3 : count C 3 = 2) :
    Equivalent C code133 :=
  equiv_1xx_of_counts C col3 3 (fun c hc => (colVal_eq_three_iff_col3 c).mp hc) (by decide) (by norm_num) h1 h3 (n3_class1_types_133 C h h1 h3)
end N4Code
