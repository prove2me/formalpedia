-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4.coverage_part1
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:02:34.301273+00:00
-- url     : https://prove2.me/submissions/c200b0f9-23ea-425e-8b0d-2db1d7f9720e

import Definitions.hex_a0.hex_d6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell4Final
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
import Theorems.hex_e4.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell4_tetra0
import Theorems.hex_d4.hex_fc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell4_tetra1
import Theorems.hex_f5.hex_cc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell4_tetra15
import Theorems.hex_fa.hex_73.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell4_tetra2
import Theorems.hex_b6.hex_97.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell4_tetra3
import Theorems.hex_94.hex_c6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell4_tetra4
import Theorems.hex_57.hex_28.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell4_tetra5
import Theorems.hex_98.hex_82.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell4_tetra6
import Theorems.hex_38.hex_81.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell4_tetra7
import Theorems.hex_48.hex_62.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell4_tetra8
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-6 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-40931 / 3150 : ℝ) * a + (500 / 63 : ℝ) * b + (-190 / 63 : ℝ) * m + (897551 / 78750 : ℝ))
    (hs2 : 0 ≤ (6397 / 630 : ℝ) * a + (-500 / 63 : ℝ) * b + (400 / 63 : ℝ) * m + (-150337 / 15750 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs3 : 0 ≤ (-483 / 50 : ℝ) * a + (-10 / 3 : ℝ) * m + (36179 / 3750 : ℝ)
  ·
    have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (-40931 / 3150 : ℝ) * a + (500 / 63 : ℝ) * b + (-190 / 63 : ℝ) * m + (897551 / 78750 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (6397 / 630 : ℝ) * a + (-500 / 63 : ℝ) * b + (400 / 63 : ℝ) * m + (-150337 / 15750 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (-483 / 50 : ℝ) * a + (-10 / 3 : ℝ) * m + (36179 / 3750 : ℝ) := by first | assumption | linarith
    exact tetra0 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs5 : 0 ≤ (-2461 / 864 : ℝ) * a + (-575 / 108 : ℝ) * b + (25 / 27 : ℝ) * m + (70081 / 21600 : ℝ)
    ·
      have hq0 : 0 ≤ (-6250 / 1449 : ℝ) * m + (125 / 63 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 1449 : ℝ) * m + (-1573 / 252 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (500 / 63 : ℝ) * b + (-62875 / 91287 : ℝ) * m + (74015 / 15876 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (-500 / 63 : ℝ) * b + (259750 / 91287 : ℝ) * m + (2365 / 3969 : ℝ) := by first | assumption | linarith
      exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs7 : 0 ≤ (-143341 / 21480 : ℝ) * a + (-475 / 537 : ℝ) * b + (1250 / 537 : ℝ) * m + (3086161 / 537000 : ℝ)
      ·
        by_cases hs8 : 0 ≤ (-1039 / 80 : ℝ) * a + (-25 / 2 : ℝ) * b + (27819 / 2000 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-143341 / 21480 : ℝ) * a + (-475 / 537 : ℝ) * b + (1250 / 537 : ℝ) * m + (3086161 / 537000 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-1039 / 80 : ℝ) * a + (-25 / 2 : ℝ) * b + (27819 / 2000 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (61525 / 8592 : ℝ) * a + (14375 / 1074 : ℝ) * b + (-1250 / 537 : ℝ) * m + (-70081 / 8592 : ℝ) := by first | assumption | linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs10 : 0 ≤ (21931 / 1630 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-21931 / 1630 : ℝ)
          ·
            have hq0 : 0 ≤ (-12500 / 1039 : ℝ) * b + (3000 / 1039 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (6250 / 1039 : ℝ) * b + (-27819 / 4156 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-88750 / 185981 : ℝ) * b + (1250 / 537 : ℝ) * m + (11814475 / 2231772 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (1207500 / 185981 : ℝ) * b + (-1250 / 537 : ℝ) * m + (-271975 / 557943 : ℝ) := by first | assumption | linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs12 : 0 ≤ (250621 / 133920 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-34367 / 44640 : ℝ)
            ·
              have hq0 : 0 ≤ (-6250 / 1449 : ℝ) * m + (125 / 63 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 1449 : ℝ) * m + (-1573 / 252 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (500 / 63 : ℝ) * b + (-62875 / 91287 : ℝ) * m + (74015 / 15876 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-500 / 63 : ℝ) * b + (259750 / 91287 : ℝ) * m + (2365 / 3969 : ℝ) := by first | assumption | linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs14 : 0 ≤ (71691 / 8560 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-55131 / 8560 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (105341 / 18440 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-105341 / 18440 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (71691 / 8560 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-55131 / 8560 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-1253105 / 789232 : ℝ) * a + (896875 / 98654 : ℝ) * b + (-1250 / 461 : ℝ) * m + (515505 / 789232 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs16 : 0 ≤ (1207500 / 185981 : ℝ) * b + (-1250 / 537 : ℝ) * m + (-271975 / 557943 : ℝ)
                ·
                  have hq0 : 0 ≤ (-12500 / 1039 : ℝ) * b + (3000 / 1039 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (6250 / 1039 : ℝ) * b + (-27819 / 4156 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-88750 / 185981 : ℝ) * b + (1250 / 537 : ℝ) * m + (11814475 / 2231772 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (1207500 / 185981 : ℝ) * b + (-1250 / 537 : ℝ) * m + (-271975 / 557943 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-6250 / 1449 : ℝ) * m + (125 / 63 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 1449 : ℝ) * m + (-1573 / 252 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (500 / 63 : ℝ) * b + (-62875 / 91287 : ℝ) * m + (74015 / 15876 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-500 / 63 : ℝ) * b + (259750 / 91287 : ℝ) * m + (2365 / 3969 : ℝ) := by first | assumption | linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs19 : 0 ≤ (-3628775 / 386962 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (3498375 / 386962 : ℝ)
        ·
          have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (21931 / 1630 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-21931 / 1630 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-3628775 / 386962 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (3498375 / 386962 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (99981 / 11870 : ℝ) * a + (-3450 / 1187 : ℝ) * m + (-84111 / 11870 : ℝ) := by first | assumption | linarith
          exact tetra3 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs21 : 0 ≤ (250621 / 133920 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-34367 / 44640 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (2813 / 540 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-991 / 180 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (250621 / 133920 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-34367 / 44640 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (145151 / 26784 : ℝ) * a + (29675 / 3348 : ℝ) * b + (-4225 / 837 : ℝ) * m + (-46645 / 8928 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs23 : 0 ≤ (71691 / 8560 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-55131 / 8560 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (105341 / 18440 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-105341 / 18440 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (71691 / 8560 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-55131 / 8560 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-1253105 / 789232 : ℝ) * a + (896875 / 98654 : ℝ) * b + (-1250 / 461 : ℝ) * m + (515505 / 789232 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs25 : 0 ≤ (-25 / 4 : ℝ) * a + (-88750 / 185981 : ℝ) * b + (1250 / 537 : ℝ) * m + (11814475 / 2231772 : ℝ)
              ·
                have hq0 : 0 ≤ (-12500 / 1039 : ℝ) * b + (3000 / 1039 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (6250 / 1039 : ℝ) * b + (-27819 / 4156 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-88750 / 185981 : ℝ) * b + (1250 / 537 : ℝ) * m + (11814475 / 2231772 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (1207500 / 185981 : ℝ) * b + (-1250 / 537 : ℝ) * m + (-271975 / 557943 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-12500 / 1039 : ℝ) * b + (3000 / 1039 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (2615000 / 478979 : ℝ) * b + (1250 / 461 : ℝ) * m + (-252521 / 478979 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (6250 / 1039 : ℝ) * b + (19975 / 4156 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (13425 / 1844 : ℝ) * a + (266250 / 478979 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-11814475 / 1915916 : ℝ) := by first | assumption | linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-6 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-40931 / 3150 : ℝ) * a + (500 / 63 : ℝ) * b + (-190 / 63 : ℝ) * m + (897551 / 78750 : ℝ))
    (hs2 : ¬ (0 ≤ (6397 / 630 : ℝ) * a + (-500 / 63 : ℝ) * b + (400 / 63 : ℝ) * m + (-150337 / 15750 : ℝ)))
    (hs28 : 0 ≤ (-2813 / 540 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (55073 / 13500 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs29 : 0 ≤ (-2461 / 864 : ℝ) * a + (-575 / 108 : ℝ) * b + (25 / 27 : ℝ) * m + (70081 / 21600 : ℝ)
  ·
    have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (-2813 / 540 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (55073 / 13500 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-2461 / 864 : ℝ) * a + (-575 / 108 : ℝ) * b + (25 / 27 : ℝ) * m + (70081 / 21600 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (-6397 / 1440 : ℝ) * a + (125 / 36 : ℝ) * b + (-25 / 9 : ℝ) * m + (150337 / 36000 : ℝ) := by first | assumption | linarith
    exact tetra1 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs31 : 0 ≤ (-143341 / 21480 : ℝ) * a + (-475 / 537 : ℝ) * b + (1250 / 537 : ℝ) * m + (3086161 / 537000 : ℝ)
    ·
      by_cases hs32 : 0 ≤ (-1039 / 80 : ℝ) * a + (-25 / 2 : ℝ) * b + (27819 / 2000 : ℝ)
      ·
        have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-143341 / 21480 : ℝ) * a + (-475 / 537 : ℝ) * b + (1250 / 537 : ℝ) * m + (3086161 / 537000 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-1039 / 80 : ℝ) * a + (-25 / 2 : ℝ) * b + (27819 / 2000 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (61525 / 8592 : ℝ) * a + (14375 / 1074 : ℝ) * b + (-1250 / 537 : ℝ) * m + (-70081 / 8592 : ℝ) := by first | assumption | linarith
        exact tetra2 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-12500 / 1039 : ℝ) * b + (3000 / 1039 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (6250 / 1039 : ℝ) * b + (-27819 / 4156 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-88750 / 185981 : ℝ) * b + (1250 / 537 : ℝ) * m + (11814475 / 2231772 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (1207500 / 185981 : ℝ) * b + (-1250 / 537 : ℝ) * m + (-271975 / 557943 : ℝ) := by first | assumption | linarith
        exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs35 : 0 ≤ (-3628775 / 386962 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (3498375 / 386962 : ℝ)
      ·
        have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (21931 / 1630 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-21931 / 1630 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-3628775 / 386962 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (3498375 / 386962 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (99981 / 11870 : ℝ) * a + (-3450 / 1187 : ℝ) * m + (-84111 / 11870 : ℝ) := by first | assumption | linarith
        exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs37 : 0 ≤ (2813 / 540 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-991 / 180 : ℝ)
        ·
          by_cases hs38 : 0 ≤ (250621 / 133920 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-34367 / 44640 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (2813 / 540 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-991 / 180 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (250621 / 133920 : ℝ) * a + (-35875 / 3348 : ℝ) * b + (2675 / 837 : ℝ) * m + (-34367 / 44640 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (145151 / 26784 : ℝ) * a + (29675 / 3348 : ℝ) * b + (-4225 / 837 : ℝ) * m + (-46645 / 8928 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs40 : 0 ≤ (105341 / 18440 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-105341 / 18440 : ℝ)
            ·
              by_cases hs41 : 0 ≤ (71691 / 8560 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-55131 / 8560 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (105341 / 18440 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-105341 / 18440 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (71691 / 8560 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-55131 / 8560 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-1253105 / 789232 : ℝ) * a + (896875 / 98654 : ℝ) * b + (-1250 / 461 : ℝ) * m + (515505 / 789232 : ℝ) := by first | assumption | linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs43 : 0 ≤ (-25 / 4 : ℝ) * a + (-88750 / 185981 : ℝ) * b + (1250 / 537 : ℝ) * m + (11814475 / 2231772 : ℝ)
                ·
                  have hq0 : 0 ≤ (-12500 / 1039 : ℝ) * b + (3000 / 1039 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (6250 / 1039 : ℝ) * b + (-27819 / 4156 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-88750 / 185981 : ℝ) * b + (1250 / 537 : ℝ) * m + (11814475 / 2231772 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (1207500 / 185981 : ℝ) * b + (-1250 / 537 : ℝ) * m + (-271975 / 557943 : ℝ) := by first | assumption | linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-12500 / 1039 : ℝ) * b + (3000 / 1039 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (2615000 / 478979 : ℝ) * b + (1250 / 461 : ℝ) * m + (-252521 / 478979 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (6250 / 1039 : ℝ) * b + (19975 / 4156 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (13425 / 1844 : ℝ) * a + (266250 / 478979 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-11814475 / 1915916 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs46 : 0 ≤ (-25 / 4 : ℝ) * a + (-88750 / 185981 : ℝ) * b + (1250 / 537 : ℝ) * m + (11814475 / 2231772 : ℝ)
              ·
                have hq0 : 0 ≤ (-12500 / 1039 : ℝ) * b + (3000 / 1039 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (6250 / 1039 : ℝ) * b + (-27819 / 4156 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-88750 / 185981 : ℝ) * b + (1250 / 537 : ℝ) * m + (11814475 / 2231772 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (1207500 / 185981 : ℝ) * b + (-1250 / 537 : ℝ) * m + (-271975 / 557943 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-12500 / 1039 : ℝ) * b + (3000 / 1039 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (2615000 / 478979 : ℝ) * b + (1250 / 461 : ℝ) * m + (-252521 / 478979 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (6250 / 1039 : ℝ) * b + (19975 / 4156 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (13425 / 1844 : ℝ) * a + (266250 / 478979 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-11814475 / 1915916 : ℝ) := by first | assumption | linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs49 : 0 ≤ (105341 / 18440 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-105341 / 18440 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (105341 / 18440 : ℝ) * a + (-475 / 461 : ℝ) * b + (1250 / 461 : ℝ) * m + (-105341 / 18440 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (71691 / 8560 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-55131 / 8560 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-1253105 / 789232 : ℝ) * a + (896875 / 98654 : ℝ) * b + (-1250 / 461 : ℝ) * m + (515505 / 789232 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs51 : 0 ≤ (25 / 4 : ℝ) * a + (6250 / 1039 : ℝ) * b + (-27819 / 4156 : ℝ)
            ·
              by_cases hs52 : 0 ≤ (-25 / 4 : ℝ) * a + (-88750 / 185981 : ℝ) * b + (1250 / 537 : ℝ) * m + (11814475 / 2231772 : ℝ)
              ·
                have hq0 : 0 ≤ (-12500 / 1039 : ℝ) * b + (3000 / 1039 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (6250 / 1039 : ℝ) * b + (-27819 / 4156 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-88750 / 185981 : ℝ) * b + (1250 / 537 : ℝ) * m + (11814475 / 2231772 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (1207500 / 185981 : ℝ) * b + (-1250 / 537 : ℝ) * m + (-271975 / 557943 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs54 : 0 ≤ (-475 / 461 : ℝ) * a + (2615000 / 478979 : ℝ) * b + (1250 / 461 : ℝ) * m + (-252521 / 478979 : ℝ)
                ·
                  have hq0 : 0 ≤ (-12500 / 1039 : ℝ) * b + (3000 / 1039 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (2615000 / 478979 : ℝ) * b + (1250 / 461 : ℝ) * m + (-252521 / 478979 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (6250 / 1039 : ℝ) * b + (19975 / 4156 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (13425 / 1844 : ℝ) * a + (266250 / 478979 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-11814475 / 1915916 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-237500 / 124341 : ℝ) * a + (-237500 / 124341 : ℝ) * b + (625000 / 124341 : ℝ) * m + (237500 / 124341 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (3583525 / 497364 : ℝ) * a + (118750 / 124341 : ℝ) * b + (-312500 / 124341 : ℝ) * m + (-3086161 / 497364 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (493525 / 248682 : ℝ) * a + (-1307500 / 124341 : ℝ) * b + (-649375 / 124341 : ℝ) * m + (252521 / 248682 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-517225 / 71052 : ℝ) * a + (203750 / 17763 : ℝ) * b + (48125 / 17763 : ℝ) * m + (304069 / 71052 : ℝ) := by first | assumption | linarith
                  exact tetra15 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-237500 / 124341 : ℝ) * a + (-237500 / 124341 : ℝ) * b + (625000 / 124341 : ℝ) * m + (237500 / 124341 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (3583525 / 497364 : ℝ) * a + (118750 / 124341 : ℝ) * b + (-312500 / 124341 : ℝ) * m + (-3086161 / 497364 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (493525 / 248682 : ℝ) * a + (-1307500 / 124341 : ℝ) * b + (-649375 / 124341 : ℝ) * m + (252521 / 248682 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-517225 / 71052 : ℝ) * a + (203750 / 17763 : ℝ) * b + (48125 / 17763 : ℝ) * m + (304069 / 71052 : ℝ) := by first | assumption | linarith
              exact tetra15 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-6 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-40931 / 3150 : ℝ) * a + (500 / 63 : ℝ) * b + (-190 / 63 : ℝ) * m + (897551 / 78750 : ℝ))
    (hs2 : 0 ≤ (6397 / 630 : ℝ) * a + (-500 / 63 : ℝ) * b + (400 / 63 : ℝ) * m + (-150337 / 15750 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-6 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-40931 / 3150 : ℝ) * a + (500 / 63 : ℝ) * b + (-190 / 63 : ℝ) * m + (897551 / 78750 : ℝ))
    (hs2 : ¬ (0 ≤ (6397 / 630 : ℝ) * a + (-500 / 63 : ℝ) * b + (400 / 63 : ℝ) * m + (-150337 / 15750 : ℝ)))
    (hs28 : 0 ≤ (-2813 / 540 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (55073 / 13500 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell4
