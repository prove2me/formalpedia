-- Prove2me | solution 1 for N4Code.wordTransform_refl_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:10:54.247392+00:00
-- url     : https://prove2.me/submissions/a8fec852-683b-4ac0-af7e-6a2c47e2a972

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (f : Fin n → Bool) :
    wordTransformInv (Equiv.refl (Fin n)) f = wordTransform (Equiv.refl (Fin n)) f := by
  funext y t
  rfl
end N4Code
