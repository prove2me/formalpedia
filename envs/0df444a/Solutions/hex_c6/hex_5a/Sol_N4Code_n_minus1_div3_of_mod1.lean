-- Prove2me | solution 1 for N4Code.n_minus1_div3_of_mod1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:19.462855+00:00
-- url     : https://prove2.me/submissions/9caa04c8-ee69-4546-8200-1a2e58c43525

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (h : n % 3 = 1) (_hn1 : 1 ≤ n) : (n - 1) / 3 = n / 3 := by
  have hn : n = 3 * (n / 3) + 1 := by rw [← Nat.mod_add_div n 3]; omega
  have h1 : n - 1 = 3 * (n / 3) := by omega
  rw [h1, Nat.mul_comm, Nat.mul_div_left (n / 3) (by decide : 0 < 3)]
end N4Code
