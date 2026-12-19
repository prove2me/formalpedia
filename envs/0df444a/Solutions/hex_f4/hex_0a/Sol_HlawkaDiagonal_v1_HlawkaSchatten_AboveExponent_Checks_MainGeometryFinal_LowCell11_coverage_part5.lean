-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11.coverage_part5
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:51:33.348488+00:00
-- url     : https://prove2.me/submissions/b20840e6-b85e-44dc-b5ef-667db82c0476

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
import Theorems.hex_78.hex_11.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell11_tetra10
import Theorems.hex_89.hex_8a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell11_tetra11
import Theorems.hex_62.hex_1e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell11_tetra12
import Theorems.hex_16.hex_31.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell11_tetra2
import Theorems.hex_5e.hex_24.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell11_tetra3
import Theorems.hex_92.hex_03.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell11_tetra4
import Theorems.hex_de.hex_84.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell11_tetra5
import Theorems.hex_61.hex_d2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell11_tetra6
import Theorems.hex_4e.hex_31.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell11_tetra7
import Theorems.hex_db.hex_6e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell11_tetra8
import Theorems.hex_b3.hex_cc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell11_tetra9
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
    (hs9 : ¬ (0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs119 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ)
  ·
    by_cases hs120 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ)
    ·
      have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
      have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
      have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
      have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
      exact tetra3 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs122 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ)
      ·
        have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
        have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
        exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs124 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ)
        ·
          have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
          have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
          have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs126 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ)
          ·
            have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
            have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs128 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
            ·
              have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
              have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs130 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
              ·
                by_cases hs131 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                ·
                  have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                  have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs135 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ)
    ·
      have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
      have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
      exact tetra4 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs137 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
      ·
        have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
        have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
        have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
        exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs139 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ)
        ·
          have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
          have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
          have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs141 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ)
          ·
            by_cases hs142 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
            ·
              have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
              have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs144 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
              ·
                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs146 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                ·
                  have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                  have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs148 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ)
                  ·
                    by_cases hs149 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                      have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs151 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                        exact tetra11 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                        have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                        exact tetra12 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs154 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                      have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                      exact tetra12 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs157 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
            ·
              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
              have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs159 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
              ·
                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs161 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ)
                ·
                  have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                  exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs163 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                    have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                    exact tetra12 a b m hq0 hq1 hq2 hq3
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
    (hs6 : ¬ (0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ)))
    (hs166 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ))
    (hs167 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs168 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ)
  ·
    have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
    have hq1 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ) := by linarith
    have hq2 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ) := by linarith
    have hq3 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ) := by linarith
    exact tetra2 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs170 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ)
    ·
      have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
      have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
      have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
      have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
      exact tetra3 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs172 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ)
      ·
        by_cases hs173 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ)
        ·
          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
          have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
          have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs175 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
          ·
            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
            have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
            have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs177 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
            ·
              have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
              have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs179 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs181 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                ·
                  have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                  have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs184 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
        ·
          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
          have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
          have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs186 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
          ·
            have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
            have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs188 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
            ·
              have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
              have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs190 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
              ·
                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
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
    (hs9 : ¬ (0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ))),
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
    (hs6 : ¬ (0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ)))
    (hs166 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ))
    (hs167 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11
