-- Prove2me | solution 2 for Helfgott.measurableSet_majorArcs_book
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:59.091514+00:00
-- url     : https://prove2.me/submissions/e05eb711-befa-419d-94b7-5d6c6b76416e

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set Finset
open scoped BigOperators
open Helfgott
theorem solution (δ : ℝ) (r : ℕ) (x : ℝ) :
    MeasurableSet (majorArcs δ r x) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold majorArcs; first | fun_prop | continuity | measurability | simp_all | aesop)
