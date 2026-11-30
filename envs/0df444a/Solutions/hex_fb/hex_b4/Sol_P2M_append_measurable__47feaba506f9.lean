-- Prove2me | solution 1 for P2M_append_measurable__47feaba506f9
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:15:46.679967+00:00
-- url     : https://prove2.me/submissions/ab6ae224-90b6-46cc-b0aa-b26859b9bd69

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
import Theorems.hex_58.hex_e7.Thm_append_measurable
attribute [local fun_prop] append_measurable

set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
theorem _root_.solution {d : ℕ} (t : Fin 1 → ℝ) : Measurable (fun x : Fin d → ℝ ↦ append x t) := by
  unfold append
  apply measurable_pi_lambda
  intro
  split
  · fun_prop
  fun_prop
