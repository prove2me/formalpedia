-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:08:37.97392+00:00
-- url     : https://prove2.me/submissions/e136729a-c6f9-480f-b3a1-386e55fb9f4a

import Definitions.hex_d2.hex_e5.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell14Final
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
import Theorems.hex_36.hex_50.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_coverage_part1
import Theorems.hex_34.hex_1c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_coverage_part2
import Theorems.hex_3c.hex_75.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_coverage_part3
import Theorems.hex_4c.hex_a0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_coverage_part4
import Theorems.hex_06.hex_f2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_coverage_part5
import Theorems.hex_67.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_coverage_part6
import Theorems.hex_05.hex_c7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_coverage_part7
import Theorems.hex_e7.hex_f4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_coverage_part8
import Theorems.hex_4b.hex_cc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_coverage_part9
import Theorems.hex_2a.hex_0b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_coverage_part10
import Theorems.hex_57.hex_52.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_coverage_part11
import Theorems.hex_0c.hex_ac.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_coverage_part12
import Theorems.hex_9a.hex_e1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_coverage_part13
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14
theorem _root_.solution (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (159070 / 165137 : ℝ) * a + (125 / 31 : ℝ) * b + (-95 / 62 : ℝ) * m + (176383 / 330274 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (2522810 / 1155959 : ℝ) * a + (-125 / 31 : ℝ) * b + (2215 / 434 : ℝ) * m + (-10088653 / 2311918 : ℝ)
    ·
      exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part1).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
    ·
      by_cases hs30 : 0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ)
      ·
        by_cases hs31 : 0 ≤ (11464100 / 2359861 : ℝ) * a + (-1250 / 443 : ℝ) * b + (-1922140 / 2359861 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part1).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs30 hs31
        ·
          by_cases hs33 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part2).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs30 hs31 hs33
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part2).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs30 hs31 hs33
      ·
        by_cases hs94 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part3).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs30 hs94
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part3).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs30 hs94
  ·
    by_cases hs143 : 0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ)
    ·
      by_cases hs144 : 0 ≤ (11464100 / 2359861 : ℝ) * a + (-1250 / 443 : ℝ) * b + (-1922140 / 2359861 : ℝ)
      ·
        by_cases hs145 : 0 ≤ (-25228100 / 16519027 : ℝ) * a + (1250 / 443 : ℝ) * b + (-25 / 7 : ℝ) * m + (50443265 / 16519027 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part4).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs144 hs145
        ·
          by_cases hs147 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ)
          ·
            by_cases hs148 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-321952 / 106743 : ℝ) * m + (3300212 / 889525 : ℝ)
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part4).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs144 hs145 hs147 hs148
            ·
              by_cases hs150 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part5).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs144 hs145 hs147 hs148 hs150
              ·
                by_cases hs152 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ)
                ·
                  by_cases hs153 : 0 ≤ (-7675 / 496 : ℝ) * a + (6125 / 496 : ℝ) * b + (-221585 / 35712 : ℝ) * m + (266225 / 35712 : ℝ)
                  ·
                    exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part5).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs144 hs145 hs147 hs148 hs150 hs152 hs153
                  ·
                    by_cases hs155 : 0 ≤ (-95 / 62 : ℝ) * a + (125 / 31 : ℝ) * b + (5105 / 4464 : ℝ) * m + (-5105 / 4464 : ℝ)
                    ·
                      exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part6).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs144 hs145 hs147 hs148 hs150 hs152 hs153 hs155
                    ·
                      by_cases hs157 : 0 ≤ (-583975 / 384428 : ℝ) * a + (3570625 / 768856 : ℝ) * b + (-1 / 4 : ℝ)
                      ·
                        exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part6).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs144 hs145 hs147 hs148 hs150 hs152 hs153 hs155 hs157
                      ·
                        by_cases hs159 : 0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ)
                        ·
                          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part7).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs144 hs145 hs147 hs148 hs150 hs152 hs153 hs155 hs157 hs159
                        ·
                          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part7).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs144 hs145 hs147 hs148 hs150 hs152 hs153 hs155 hs157 hs159
                ·
                  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part8).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs144 hs145 hs147 hs148 hs150 hs152
          ·
            by_cases hs227 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ)
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part8).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs144 hs145 hs147 hs227
            ·
              by_cases hs229 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part9).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs144 hs145 hs147 hs227 hs229
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part9).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs144 hs145 hs147 hs227 hs229
      ·
        exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part10).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs144
    ·
      by_cases hs313 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ)
      ·
        exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part10).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs313
      ·
        by_cases hs341 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part11).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs313 hs341
        ·
          by_cases hs379 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part11).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs313 hs341 hs379
          ·
            by_cases hs383 : 0 ≤ (-95 / 62 : ℝ) * a + (125 / 31 : ℝ) * b + (5105 / 4464 : ℝ) * m + (-5105 / 4464 : ℝ)
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part12).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs313 hs341 hs379 hs383
            ·
              by_cases hs401 : 0 ≤ (-583975 / 384428 : ℝ) * a + (3570625 / 768856 : ℝ) * b + (-1 / 4 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part12).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs313 hs341 hs379 hs383 hs401
              ·
                by_cases hs403 : 0 ≤ (-134045 / 96107 : ℝ) * a + (748625 / 192214 : ℝ) * b + (5 / 4 : ℝ) * m + (-5 / 4 : ℝ)
                ·
                  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part13).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs313 hs341 hs379 hs383 hs401 hs403
                ·
                  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part13).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs143 hs313 hs341 hs379 hs383 hs401 hs403
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14
