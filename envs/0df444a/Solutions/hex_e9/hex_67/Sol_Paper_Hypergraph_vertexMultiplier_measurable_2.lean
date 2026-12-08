-- Prove2me | solution 2 for Paper.Hypergraph.vertexMultiplier_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:27:18.724733+00:00
-- url     : https://prove2.me/submissions/22ec64f8-23df-4dbb-b875-4bf69febf0c6

import Definitions.hex_60.hex_07.Def_Paper_TwoTerminalRounding
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_e2.hex_3e.Def_Paper_RoundingAveraging
set_option autoImplicit true
noncomputable section
open scoped BigOperators
open MeasureTheory Set
open Paper Paper.Hypergraph
theorem solution (x d : ℕ → ℝ) (v : ℕ) :
    Measurable (vertexMultiplier x d v) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold vertexMultiplier; first | fun_prop | continuity | measurability | simp_all | aesop)
