-- Prove2me | solution 1 for N4Code.argminType_is_type
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:26:07.129702+00:00
-- url     : https://prove2.me/submissions/ab466b56-e285-4d32-aee4-2fc04e886bc4

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) :
    colVal (argminType C) = 3 ∨ colVal (argminType C) = 5 ∨ colVal (argminType C) = 6 := by
  unfold argminType
  by_cases h1 : count C 3 ≤ count C 5 ∧ count C 3 ≤ count C 6
  · simp [h1]
    left
    decide
  · by_cases h2 : count C 5 ≤ count C 6
    · simp [h1, h2]
      right; left; decide
    · simp [h1, h2]
      right; right; decide
end N4Code
