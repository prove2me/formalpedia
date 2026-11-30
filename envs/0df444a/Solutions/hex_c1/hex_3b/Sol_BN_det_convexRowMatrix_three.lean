-- Prove2me | solution 1 for BN.det_convexRowMatrix_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:09:41.839877+00:00
-- url     : https://prove2.me/submissions/cd17650a-7a24-4ed6-8308-9ff257ee770a

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_4c.hex_a2.Thm_BN_convex_three_slope
import Theorems.hex_d9.hex_47.Thm_BN_det_row3Triple
attribute [local simp] BN.row3_zero
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two

set_option autoImplicit true
open Function Matrix Set
open BN
variable {f : ℝ → ℝ}
namespace BN
theorem _root_.solution
    (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) {t u v : ℝ}
    (ht : 0 < t) (htu : t ≤ u) (huv : u ≤ v) :
    0 ≤ (row3Triple (f := f) t u v).det := by
  rw [det_row3Triple]
  rcases htu.eq_or_lt with rfl | htu
  · ring_nf; simp
  · rcases huv.eq_or_lt with rfl | huv
    · ring_nf; simp
    · exact convex_three_slope hf ht htu huv
end BN
