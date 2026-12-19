-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:14:36.477508+00:00
-- url     : https://prove2.me/submissions/33a9e4e0-8157-4a39-b97c-488dc4e08925

import Definitions.hex_b7.hex_71.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell15Final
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
import Theorems.hex_b1.hex_9b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part1
import Theorems.hex_0a.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part2
import Theorems.hex_16.hex_c6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part3
import Theorems.hex_0f.hex_6d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part4
import Theorems.hex_3a.hex_d8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part5
import Theorems.hex_dd.hex_f9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part6
import Theorems.hex_43.hex_ec.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part7
import Theorems.hex_e3.hex_48.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part8
import Theorems.hex_d2.hex_80.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part9
import Theorems.hex_0b.hex_ca.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part10
import Theorems.hex_18.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part11
import Theorems.hex_a7.hex_62.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part12
import Theorems.hex_2c.hex_f3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part13
import Theorems.hex_64.hex_9b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage_part14
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15
theorem _root_.solution (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-18 / 25 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  by_cases hs1 : 0 ≤ (-36075 / 6517 : ℝ) * a + (1250 / 343 : ℝ) * b + (-475 / 343 : ℝ) * m + (405 / 133 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (419000 / 58653 : ℝ) * a + (-1250 / 343 : ℝ) * b + (10000 / 1029 : ℝ) * m + (-10400 / 1197 : ℝ)
    ·
      exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part1).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
    ·
      by_cases hs20 : 0 ≤ (-595 / 209 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-47 / 209 : ℝ)
      ·
        exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part1).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs20
      ·
        exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part2).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs20
  ·
    by_cases hs81 : 0 ≤ (-595 / 209 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-47 / 209 : ℝ)
    ·
      by_cases hs82 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ)
      ·
        by_cases hs83 : 0 ≤ (-16760 / 4389 : ℝ) * a + (150 / 77 : ℝ) * b + (-400 / 77 : ℝ) * m + (2912 / 627 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part2).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs82 hs83
        ·
          by_cases hs85 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ)
          ·
            by_cases hs86 : 0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ)
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part3).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs82 hs83 hs85 hs86
            ·
              by_cases hs88 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part3).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs82 hs83 hs85 hs86 hs88
              ·
                by_cases hs90 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
                ·
                  by_cases hs91 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ)
                  ·
                    by_cases hs92 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ)
                    ·
                      exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part4).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs82 hs83 hs85 hs86 hs88 hs90 hs91 hs92
                    ·
                      exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part4).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs82 hs83 hs85 hs86 hs88 hs90 hs91 hs92
                  ·
                    exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part5).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs82 hs83 hs85 hs86 hs88 hs90 hs91
                ·
                  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part5).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs82 hs83 hs85 hs86 hs88 hs90
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part6).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs82 hs83 hs85
      ·
        exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part6).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs82
    ·
      by_cases hs259 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ)
      ·
        by_cases hs260 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ)
        ·
          by_cases hs261 : 0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part7).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs260 hs261
          ·
            by_cases hs263 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part7).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs260 hs261 hs263
            ·
              by_cases hs265 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
              ·
                by_cases hs266 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ)
                ·
                  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part8).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs260 hs261 hs263 hs265 hs266
                ·
                  by_cases hs268 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
                  ·
                    exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part8).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs260 hs261 hs263 hs265 hs266 hs268
                  ·
                    exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part9).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs260 hs261 hs263 hs265 hs266 hs268
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part9).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs260 hs261 hs263 hs265
        ·
          by_cases hs360 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part10).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs260 hs360
          ·
            by_cases hs364 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ)
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part10).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs260 hs360 hs364
            ·
              by_cases hs366 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part11).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs260 hs360 hs364 hs366
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part11).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs260 hs360 hs364 hs366
      ·
        by_cases hs423 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part12).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs423
        ·
          by_cases hs447 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
          ·
            by_cases hs448 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ)
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part12).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs423 hs447 hs448
            ·
              by_cases hs450 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part13).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs423 hs447 hs448 hs450
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part13).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs423 hs447 hs448 hs450
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage_part14) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs81 hs259 hs423 hs447
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15
