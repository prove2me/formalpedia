-- Prove2me | solution 1 for N4Code.linY1_Y4_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:56.359169+00:00
-- url     : https://prove2.me/submissions/775fd67c-ecff-4623-b035-c79d5e7be80d

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_6a.hex_b0.Thm_N4Code_gY1_gY4_disjoint

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    ¬ (linY1 C t y ∧ linY4 C t y) :=
  gY1_gY4_disjoint (linO C) (linP C) t y
end N4Code
