-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11.coverage_part2
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:50:31.011009+00:00
-- url     : https://prove2.me/submissions/72633524-c940-4ae7-b816-48fadc9118b1

import Definitions.hex_55.hex_82.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell11Final
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_16.hex_31.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell11_tetra2
import Theorems.hex_5e.hex_24.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell11_tetra3
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (43 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-63 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-5700 / 1411 : ℝ) * a + (100 / 17 : ℝ) * b + (-149 / 1411 : ℝ))
    (hs2 : ¬ (0 ≤ (991350 / 3164873 : ℝ) * a + (-100 / 17 : ℝ) * b + (5000 / 2243 : ℝ) * m + (7330030 / 3164873 : ℝ)))
    (hs6 : 0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ))
    (hs7 : ¬ (0 ≤ (-2800 / 1411 : ℝ) * a + (-100 / 17 : ℝ) * b + (6660 / 1411 : ℝ)))
    (hs9 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ))
    (hs10 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ))
    (hs11 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
  have hq1 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ) := by linarith
  have hq2 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ) := by linarith
  have hq3 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ) := by linarith
  exact tetra2 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (43 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-63 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-5700 / 1411 : ℝ) * a + (100 / 17 : ℝ) * b + (-149 / 1411 : ℝ))
    (hs2 : ¬ (0 ≤ (991350 / 3164873 : ℝ) * a + (-100 / 17 : ℝ) * b + (5000 / 2243 : ℝ) * m + (7330030 / 3164873 : ℝ)))
    (hs6 : 0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ))
    (hs7 : ¬ (0 ≤ (-2800 / 1411 : ℝ) * a + (-100 / 17 : ℝ) * b + (6660 / 1411 : ℝ)))
    (hs9 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ))
    (hs10 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ))
    (hs11 : ¬ (0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ)))
    (hs13 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
  have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
  have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
  have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
  exact tetra3 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (43 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-63 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-5700 / 1411 : ℝ) * a + (100 / 17 : ℝ) * b + (-149 / 1411 : ℝ))
    (hs2 : ¬ (0 ≤ (991350 / 3164873 : ℝ) * a + (-100 / 17 : ℝ) * b + (5000 / 2243 : ℝ) * m + (7330030 / 3164873 : ℝ)))
    (hs6 : 0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ))
    (hs7 : ¬ (0 ≤ (-2800 / 1411 : ℝ) * a + (-100 / 17 : ℝ) * b + (6660 / 1411 : ℝ)))
    (hs9 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ))
    (hs10 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ))
    (hs11 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (43 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-63 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-5700 / 1411 : ℝ) * a + (100 / 17 : ℝ) * b + (-149 / 1411 : ℝ))
    (hs2 : ¬ (0 ≤ (991350 / 3164873 : ℝ) * a + (-100 / 17 : ℝ) * b + (5000 / 2243 : ℝ) * m + (7330030 / 3164873 : ℝ)))
    (hs6 : 0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ))
    (hs7 : ¬ (0 ≤ (-2800 / 1411 : ℝ) * a + (-100 / 17 : ℝ) * b + (6660 / 1411 : ℝ)))
    (hs9 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ))
    (hs10 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ))
    (hs11 : ¬ (0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ)))
    (hs13 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11
