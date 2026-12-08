-- Prove2me | solution 3 for N4Code.wordTransform_refl_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:24.983365+00:00
-- url     : https://prove2.me/submissions/13e6771b-3a73-4436-b6a5-be57e5390ab9

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution {n : ℕ} (f : Fin n → Bool) :
    wordTransformInv (Equiv.refl (Fin n)) f = wordTransform (Equiv.refl (Fin n)) f := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold wordTransformInv; try unfold Equiv.refl; try unfold wordTransform; first | rfl | omega | ring | norm_num | simp_all | grind)
