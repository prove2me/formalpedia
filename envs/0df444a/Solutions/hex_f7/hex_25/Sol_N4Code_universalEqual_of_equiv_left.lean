-- Prove2me | solution 1 for N4Code.universalEqual_of_equiv_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:57.281343+00:00
-- url     : https://prove2.me/submissions/f7ccda4a-6b36-4eec-97b1-d9608da52c67

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C D R : Code n} (hRD : Equivalent R D)
    (h : UniversalEqual R C) : UniversalEqual D C := by
  intro ε h0 h1
  have h1' := (universalEqual_of_equivalent R D hRD) ε h0 h1
  have h2' := h ε h0 h1
  linarith
end N4Code
