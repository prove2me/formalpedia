-- Prove2me | solution 1 for N4Code.universalStrictBetter_of_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:21:06.283567+00:00
-- url     : https://prove2.me/submissions/aa84a996-07cb-4d73-88f6-62a84fa91007

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_a0.hex_be.Thm_N4Code_lambda_cast

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {m n : ℕ} (h : m = n) {C D : Code m}
    (hCD : UniversalStrictBetter C D) :
    UniversalStrictBetter (cast (congrArg Code h) C) (cast (congrArg Code h) D) := by
  intro ε h0 h1
  have hlt := hCD ε h0 h1
  rw [lambda_cast h C ε, lambda_cast h D ε]
  exact hlt
end N4Code
