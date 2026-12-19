-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:22:40.723131+00:00
-- url     : https://prove2.me/submissions/bb85f63b-64ca-4411-a195-dd54e0611010

import Definitions.hex_85.hex_fc.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell19Final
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
import Theorems.hex_d5.hex_0d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part1
import Theorems.hex_de.hex_5e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part2
import Theorems.hex_5a.hex_40.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part3
import Theorems.hex_b7.hex_83.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part4
import Theorems.hex_76.hex_64.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part5
import Theorems.hex_30.hex_e1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part6
import Theorems.hex_5e.hex_f5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part7
import Theorems.hex_c4.hex_c8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part8
import Theorems.hex_88.hex_4b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part9
import Theorems.hex_fc.hex_41.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part10
import Theorems.hex_27.hex_8a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part11
import Theorems.hex_4d.hex_a1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part12
import Theorems.hex_78.hex_a5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part13
import Theorems.hex_1c.hex_43.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part14
import Theorems.hex_fd.hex_34.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part15
import Theorems.hex_6d.hex_2f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part16
import Theorems.hex_0f.hex_51.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part17
import Theorems.hex_50.hex_1e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell19_coverage_part18
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19
theorem _root_.solution (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (23 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-6128 / 1365 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (7747 / 2275 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (148412 / 4641 : ℝ) * a + (-1000 / 273 : ℝ) * b + (110200 / 4641 : ℝ) * m + (-329713 / 7735 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-19756 / 595 : ℝ) * a + (-380 / 17 : ℝ) * m + (130707 / 2975 : ℝ)
      ·
        exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part1).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs3
      ·
        by_cases hs5 : 0 ≤ (-363176 / 955115 : ℝ) * a + (-102600 / 27289 : ℝ) * b + (1900 / 941 : ℝ) * m + (874422 / 4775575 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part1).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs3 hs5
        ·
          by_cases hs7 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part2).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs3 hs5 hs7
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part2).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs3 hs5 hs7
    ·
      by_cases hs60 : 0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ)
      ·
        by_cases hs61 : 0 ≤ (-363176 / 955115 : ℝ) * a + (-102600 / 27289 : ℝ) * b + (1900 / 941 : ℝ) * m + (874422 / 4775575 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part3).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs60 hs61
        ·
          by_cases hs63 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part3).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs60 hs61 hs63
          ·
            by_cases hs67 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
            ·
              by_cases hs68 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part4).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs60 hs61 hs63 hs67 hs68
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part4).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs60 hs61 hs63 hs67 hs68
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part5).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs60 hs61 hs63 hs67
      ·
        exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part5).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2 hs60
  ·
    by_cases hs155 : 0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ)
    ·
      by_cases hs156 : 0 ≤ (-363176 / 955115 : ℝ) * a + (-102600 / 27289 : ℝ) * b + (1900 / 941 : ℝ) * m + (874422 / 4775575 : ℝ)
      ·
        by_cases hs157 : 0 ≤ (-74206 / 27289 : ℝ) * a + (8500 / 27289 : ℝ) * b + (-1900 / 941 : ℝ) * m + (989139 / 272890 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part6).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs156 hs157
        ·
          by_cases hs159 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ)
          ·
            by_cases hs160 : 0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ)
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part6).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs156 hs157 hs159 hs160
            ·
              by_cases hs162 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part7).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs156 hs157 hs159 hs160 hs162
              ·
                by_cases hs164 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
                ·
                  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part7).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs156 hs157 hs159 hs160 hs162 hs164
                ·
                  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part8).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs156 hs157 hs159 hs160 hs162 hs164
          ·
            by_cases hs247 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part8).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs156 hs157 hs159 hs247
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part9).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs156 hs157 hs159 hs247
      ·
        by_cases hs306 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part9).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs156 hs306
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part10).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs156 hs306
    ·
      by_cases hs391 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ)
      ·
        by_cases hs392 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ)
        ·
          by_cases hs393 : 0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part10).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs393
          ·
            by_cases hs395 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part11).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs393 hs395
            ·
              by_cases hs397 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part11).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs393 hs395 hs397
              ·
                by_cases hs399 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
                ·
                  by_cases hs400 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                  ·
                    by_cases hs401 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ)
                    ·
                      exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part12).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs393 hs395 hs397 hs399 hs400 hs401
                    ·
                      by_cases hs403 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                      ·
                        exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part12).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs393 hs395 hs397 hs399 hs400 hs401 hs403
                      ·
                        exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part13).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs393 hs395 hs397 hs399 hs400 hs401 hs403
                  ·
                    exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part13).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs393 hs395 hs397 hs399 hs400
                ·
                  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part14).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs393 hs395 hs397 hs399
        ·
          by_cases hs506 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part14).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs506
          ·
            by_cases hs508 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
            ·
              by_cases hs509 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ)
              ·
                exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part15).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs506 hs508 hs509
              ·
                by_cases hs511 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ)
                ·
                  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part15).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs506 hs508 hs509 hs511
                ·
                  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part16).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs506 hs508 hs509 hs511
            ·
              exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part16).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs392 hs506 hs508
      ·
        by_cases hs579 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
        ·
          exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part17).left a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs579
        ·
          by_cases hs597 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part17).right a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs579 hs597
          ·
            exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19.coverage_part18) a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs155 hs391 hs579 hs597
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19
