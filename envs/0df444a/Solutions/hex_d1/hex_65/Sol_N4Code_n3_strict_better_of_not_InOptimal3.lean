-- Prove2me | solution 1 for N4Code.n3_strict_better_of_not_InOptimal3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:43:44.033617+00:00
-- url     : https://prove2.me/submissions/f4999d9e-7b16-43de-a051-91d96d094174

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_17.hex_fa.Thm_N4Code_n3_classify_columns_114

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (hnot : ∀ C' : Code 3, Equivalent C C' → ¬ InOptimal3 C') :
    StrictBetter3 C := by
  rcases n3_classify_columns_114 C with hIn | hStrict
  · rcases hIn with ⟨C', hEq, hIn⟩
    exact False.elim (hnot C' hEq hIn)
  · exact hStrict
end N4Code
