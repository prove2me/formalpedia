-- Prove2me | Theorems.hex_06.hex_76.Thm_Kyprianou_Ch06_stableSupremumNotBoundedAlmostSure
-- name    : Kyprianou.Ch06.stableSupremumNotBoundedAlmostSure
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:09:20.369231+00:00
-- url     : https://prove2.me/theorems/067613b7-345d-5692-9d8f-e82928fe7758
-- title:
--   Stable scaling excludes an almost surely bounded supremum
-- statement:
--   A stable Laplace-law Lévy process of order between one and two cannot have its all-time supremum finite almost surely. A fixed positive marginal tail is rescaled beyond every finite bound.
-- source:
--   Kyprianou (2006), Exercise 6.6, stable scaling and all-time supremum.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem stableSupremumNotBoundedAlmostSure {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (alpha : ℝ)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : ℝ), 0 ≤ lambda →
      (∫ w, Real.exp (lambda * X t w) ∂P) =
        Real.exp ((t : ℝ) * lambda ^ alpha)) :
    P {w | BddAbove (range (fun t : NNReal => X t w))} ≠ 1 := by
  sorry
end Kyprianou.Ch06
