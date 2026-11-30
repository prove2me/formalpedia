-- Prove2me | solution 1 for N4Code.gY3_gY5_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:33.841117+00:00
-- url     : https://prove2.me/submissions/726accf0-ec07-4406-b87c-8cb9e5eaf8db

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n) :
    ¬ (gY3 dO dP t y ∧ gY5 dO dP t y) := by
  rintro ⟨hy3, hy5⟩
  rcases hy5 with ⟨h5a, h5b, h5c⟩
  rcases hy3 with ⟨h3a, h3b, h3c⟩
  omega
end N4Code
