-- Prove2me | solution 2 for Formalism.DimensionVariation.fjW_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:25.235482+00:00
-- url     : https://prove2.me/submissions/dfc3341f-9d5c-491c-828b-5104f3410029

import Mathlib
import Definitions.hex_46.hex_7e.Def_Formalism_ThetaSupremumBounds_StatementA
import Definitions.hex_ce.hex_c1.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_FockJet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate Real Nat
noncomputable section
open Formalism Formalism.DimensionVariation
theorem solution (a b : ℕ) : Continuous (fjW a b) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold fjW; first | fun_prop | continuity | measurability | simp_all | aesop)
