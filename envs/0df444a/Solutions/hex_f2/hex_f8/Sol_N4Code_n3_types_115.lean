-- Prove2me | solution 1 for N4Code.n3_types_115
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:49.229989+00:00
-- url     : https://prove2.me/submissions/9babd367-cb63-4a6b-9076-1f950c208e0d

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (hcols : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6)
    (h3 : count C 3 = 0) (h6 : count C 6 = 0) :
    ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 5 := by
  intro t
  rcases hcols t with hv1 | hv3 | hv5 | hv6
  · left; exact hv1
  · exfalso; have hp : 1 ≤ count C 3 := count_pos_of_colVal C t hv3; omega
  · right; exact hv5
  · exfalso; have hp : 1 ≤ count C 6 := count_pos_of_colVal C t hv6; omega
end N4Code
