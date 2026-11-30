-- Prove2me | solution 1 for append_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:16:47.903399+00:00
-- url     : https://prove2.me/submissions/12a2d9aa-b6c4-4cd6-95b1-4456e0c5a896

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
import Theorems.hex_58.hex_e7.Thm_append_measurable
import Theorems.hex_fb.hex_b4.Thm_P2M_append_measurable__47feaba506f9
attribute [local fun_prop] append_measurable
attribute [local fun_prop] append_measurable'

set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
theorem _root_.solution {d : ℕ} (x1 y1 : Fin (d + 1) → ℝ) (x y : Fin 1 → ℝ)
    : append x1 x + append y1 y = append (x1 + y1) (x + y) := by
  unfold append
  aesop
