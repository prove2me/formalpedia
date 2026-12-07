-- Prove2me | solution 2 for N4Code.wordTransform_refl_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:06:08.325747+00:00
-- url     : https://prove2.me/submissions/3f09d1e9-b66f-4b08-9819-c926e1a9e157

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution {n : ℕ} (f : Fin n → Bool) :
    wordTransformInv (Equiv.refl (Fin n)) f = wordTransform (Equiv.refl (Fin n)) f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
