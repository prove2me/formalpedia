-- Prove2me | solution 1 for N4Code.argminType_eq_col6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:27:04.277312+00:00
-- url     : https://prove2.me/submissions/90cd6b8f-216b-4904-a205-ae1f22523669

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (h : ¬ (count C 3 ≤ count C 5 ∧ count C 3 ≤ count C 6)) (h6 : ¬ count C 5 ≤ count C 6) :
    argminType C = col6 := by
  simp [argminType, h, h6]
end N4Code
