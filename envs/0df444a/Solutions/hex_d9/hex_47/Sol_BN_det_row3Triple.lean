-- Prove2me | solution 1 for BN.det_row3Triple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:55:32.0702+00:00
-- url     : https://prove2.me/submissions/8cfe04fd-cb2f-41e3-96a3-db921c90848c

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two

set_option autoImplicit true
open Function Matrix Set
open BN
variable {f : ℝ → ℝ}
namespace BN
theorem _root_.solution (t u v : ℝ) :
    (row3Triple (f := f) t u v).det =
      (u - t) * (f v - f t) - (v - t) * (f u - f t) := by
  rw [det_fin_three]
  simp [row3Triple, of_apply, row3_zero, row3_one, row3_two, cons_val_zero,
    cons_val_one, cons_val_two, vecHead, vecTail]
  ring
end BN
