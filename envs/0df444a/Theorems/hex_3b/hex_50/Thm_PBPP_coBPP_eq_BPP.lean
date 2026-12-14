-- Prove2me | Theorems.hex_3b.hex_50.Thm_PBPP_coBPP_eq_BPP
-- name    : PBPP.coBPP_eq_BPP
-- status  : Proved
-- author  : @LG
-- created : 2026-12-13T01:03:02.537121+00:00
-- url     : https://prove2.me/theorems/3b509d5e-7087-5988-8dc1-1e5a9263ad99
-- title:
--   BPP is closed under complement
-- statement:
--   The set of complements of languages in BPP is BPP itself: flipping the answer of a bounded-error randomized decider preserves the 2/3 success threshold. A standard fact (BPP = coBPP).
-- source:
--   https://lefttosolve.com/p/ComplexityTheory.P_eq_BPP ; https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ComplexityClasses.lean

import Mathlib
import Definitions.hex_77.hex_d7.Def_PBPP_BitstringEncoding
import Definitions.hex_83.hex_85.Def_PBPP_Complexity

namespace PBPP
open Set
theorem coBPP_eq_BPP : { L | Lᶜ ∈ BPP } = BPP := by sorry
end PBPP
