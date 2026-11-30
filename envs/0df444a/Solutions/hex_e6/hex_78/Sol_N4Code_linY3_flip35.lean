-- Prove2me | solution 1 for N4Code.linY3_flip35
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:26.046185+00:00
-- url     : https://prove2.me/submissions/b1077423-502c-469c-99e6-734987d096a5

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_f0.hex_b1.Thm_N4Code_linO_flip35
import Theorems.hex_bc.hex_ac.Thm_N4Code_linP_flip35
import Theorems.hex_3d.hex_6c.Thm_N4Code_flipBit_comm_flip35

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (ht : t.val < n3 + n5) :
    linY3 (linearCode n3 n5 n6) t (flip35 y) ↔ linY3 (linearCode n3 n5 n6) t y := by
  unfold linY3 gY3
  simp [flipBit_comm_flip35 t ht y, linO_flip35, linP_flip35]
end N4Code
