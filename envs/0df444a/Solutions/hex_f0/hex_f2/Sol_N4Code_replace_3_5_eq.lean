-- Prove2me | solution 1 for N4Code.replace_3_5_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:21.954424+00:00
-- url     : https://prove2.me/submissions/35c72dfc-849a-4341-8043-44768c579aa6

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n) (hcol' : C' t = col5)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u) :
    C' = replaceColumn C t col5 := by
  funext u
  by_cases hu : u = t <;> simp [replaceColumn, hu, hcol', hsame]
end N4Code
