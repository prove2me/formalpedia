-- Prove2me | solution 1 for N4Code.gY2_gY3_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:32.64675+00:00
-- url     : https://prove2.me/submissions/60938020-be7d-462a-b934-f1fc33787170

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n) :
    ¬ (gY2 dO dP t y ∧ gY3 dO dP t y) := by
  rintro ⟨hy2, hy3⟩
  rcases hy3 with ⟨h3a, h3b, h3c⟩
  rcases hy2 with hy2 | hy2
  · rcases hy2 with ⟨h2a, h2b⟩
    omega
  · rcases hy2 with ⟨h2a, h2b, h2c⟩
    omega
end N4Code
