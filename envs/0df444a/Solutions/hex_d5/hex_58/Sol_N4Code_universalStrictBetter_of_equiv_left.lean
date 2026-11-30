-- Prove2me | solution 1 for N4Code.universalStrictBetter_of_equiv_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:14.01778+00:00
-- url     : https://prove2.me/submissions/7c32e37e-782f-47e5-b833-c542cf31a277

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_13.hex_68.Thm_N4Code_lambda_equiv


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C D R : Code n} (hRD : Equivalent R D)
    (h : UniversalStrictBetter R C) : UniversalStrictBetter D C := by
  intro ε h0 h1
  have hlt := h ε h0 h1
  have heq := lambda_equiv R D hRD ε
  linarith
end N4Code
