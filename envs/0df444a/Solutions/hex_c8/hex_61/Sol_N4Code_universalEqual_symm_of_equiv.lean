-- Prove2me | solution 1 for N4Code.universalEqual_symm_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:48.597859+00:00
-- url     : https://prove2.me/submissions/8f3e4a17-3423-4e4f-84d1-9a247a77935d

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_13.hex_68.Thm_N4Code_lambda_equiv


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (h : Equivalent C C') :
    UniversalEqual C C' := by
  intro ε h0 h1
  exact (lambda_equiv C C' h ε).symm
end N4Code
