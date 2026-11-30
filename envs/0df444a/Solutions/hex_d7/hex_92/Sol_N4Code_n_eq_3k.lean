-- Prove2me | solution 1 for N4Code.n_eq_3k
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:09.679568+00:00
-- url     : https://prove2.me/submissions/603ab28d-c2e3-4440-a2c9-f8754d043d32

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (h : n % 3 = 0) (hn1 : 1 ≤ n) :
    n = n / 3 + 1 + n / 3 + (n / 3 - 1) := by
  have hn : n = 3 * (n / 3) := by
    rw [← Nat.mod_add_div n 3]
    omega
  omega
end N4Code
