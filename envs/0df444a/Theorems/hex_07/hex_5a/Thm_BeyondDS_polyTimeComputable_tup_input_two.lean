-- Prove2me | Theorems.hex_07.hex_5a.Thm_BeyondDS_polyTimeComputable_tup_input_two
-- name    : BeyondDS.polyTimeComputable_tup_input_two
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T21:20:24.319205+00:00
-- url     : https://prove2.me/theorems/075ade53-155b-5841-ba7f-117e2f1a17f2
-- title:
--   Preserve an input and two polynomial-time outputs in a self-delimiting tuple
-- statement:
--   If two functions of a bit string are computable in polynomial time in the TM2 model, the function that emits the self-delimiting tuple containing the original input and both outputs is also computable in polynomial time.
-- source:
--   Prove2Me Figure 1 and Claim 4.11 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices

import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
open QAlgorithms.Complexity
set_option autoImplicit false

namespace BeyondDS

theorem polyTimeComputable_tup_input_two (f g : Str → Str)
    (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (fun w => tup [w, f w, g w]) := by sorry

end BeyondDS
