-- Prove2me | solution 1 for N4Code.Y3_implies_htrue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:30.574538+00:00
-- url     : https://prove2.me/submissions/105bfa56-2732-4d24-ab19-2750617bc480

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_13.hex_0b.Thm_N4Code_dPp_eq_col1

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col1)
    (hy : Y3 C t y) : y t = true := by
  rcases hy with ⟨_hpp, hlt, _hdP⟩
  by_contra hnot
  have hyt : y t = false := Bool.eq_false_of_not_eq_true hnot
  have hdPp : dPp C t y = dP C y + 1 := (dPp_eq_col1 C t y hcol).2 hyt
  omega
end N4Code
