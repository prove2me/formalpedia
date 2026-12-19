-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval.contains_mul
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-14T22:57:20.528335+00:00
-- url     : https://prove2.me/submissions/3963cb84-ace0-44e2-90f0-70bf03318101

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval

private theorem constant_mul_bounds {l u y : ℝ} (hy : l ≤ y ∧ y ≤ u) (a : ℝ) :
    min (a * l) (a * u) ≤ a * y ∧ a * y ≤ max (a * l) (a * u) := by
  rcases le_total 0 a with ha | ha
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 ha),
      (mul_le_mul_of_nonneg_left hy.2 ha).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 ha),
      (mul_le_mul_of_nonpos_left hy.1 ha).trans (le_max_left _ _)⟩

private theorem rectangle_mul_bounds {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have ha := constant_mul_bounds hy a
  have hb := constant_mul_bounds hy b
  rcases le_total 0 y with hy0 | hy0
  · exact ⟨((min_le_left _ _).trans ha.1).trans (mul_le_mul_of_nonneg_right hx.1 hy0),
      ((mul_le_mul_of_nonneg_right hx.2 hy0).trans hb.2).trans (le_max_right _ _)⟩
  · exact ⟨((min_le_right _ _).trans hb.1).trans (mul_le_mul_of_nonpos_right hx.2 hy0),
      ((mul_le_mul_of_nonpos_right hx.1 hy0).trans ha.2).trans (le_max_left _ _)⟩

theorem solution {I J : RatBounds} {x y : ℝ} (_hI : Valid I) (_hJ : Valid J)
    (hx : Contains I x) (hy : Contains J y) : Contains (I.mul J) (x * y) := by
  simpa only [Contains, RatBounds.mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using
    rectangle_mul_bounds hx hy
