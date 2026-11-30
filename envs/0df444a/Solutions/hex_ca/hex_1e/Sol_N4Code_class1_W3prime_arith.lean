-- Prove2me | solution 1 for N4Code.class1_W3prime_arith
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:12.004833+00:00
-- url     : https://prove2.me/submissions/8d8baf0a-ca84-43b6-a55f-46a96cecb22a

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (hle : count C 3 ≤ count C 6) :
    count C 3 ≤ count C 6 ∧ 2 * count C 3 ≤ count C 3 + count C 6 := by
  constructor <;> omega
end N4Code
