-- Prove2me | Theorems.hex_31.hex_b2.Thm_Kyprianou_Ch10_Grey_right_ceiling_mesh_occupation
-- name    : Kyprianou.Ch10.Grey.right_ceiling_mesh_occupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:37:24.239825+00:00
-- url     : https://prove2.me/theorems/31b29260-f23f-54dd-ac40-97e1398fb661
-- title:
--   The right-ceiling occupation integral is the mesh-weighted sum
-- statement:
--   Each right-ceiling cell has constant sample value and Lebesgue measure equal to the mesh width; sum the consecutive cells.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

theorem Kyprianou.Ch10.Grey.right_ceiling_mesh_occupation (f : ℕ → ℝ≥0∞) (h : ℝ) (hh : 0 < h) (n : ℕ) :
    (∫⁻ s in Ioc (0 : ℝ) ((n : ℝ)*h), f ⌈s/h⌉₊ ∂volume) =
      ENNReal.ofReal h * ∑ i ∈ Finset.range n, f (i+1) := by sorry
