-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10.coverage_part13
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:46:35.728759+00:00
-- url     : https://prove2.me/submissions/a8c5890d-31c1-4b52-ae8a-420cf8d94fa2

import Definitions.hex_6e.hex_66.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell10Final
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
import Theorems.hex_06.hex_1c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra10
import Theorems.hex_c4.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra11
import Theorems.hex_27.hex_c2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra12
import Theorems.hex_da.hex_23.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra13
import Theorems.hex_6b.hex_69.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra14
import Theorems.hex_cd.hex_e6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra15
import Theorems.hex_a3.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra7
import Theorems.hex_26.hex_07.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra8
import Theorems.hex_eb.hex_e0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-43 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ)))
    (hs239 : ¬ (0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ)))
    (hs397 : ¬ (0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)))
    (hs423 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ))
    (hs424 : ¬ (0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)))
    (hs428 : ¬ (0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)))
    (hs432 : ¬ (0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ)))
    (hs434 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
  have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
  have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
  have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
  exact tetra13 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-43 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ)))
    (hs239 : ¬ (0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ)))
    (hs397 : ¬ (0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)))
    (hs423 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ))
    (hs424 : ¬ (0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)))
    (hs428 : ¬ (0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)))
    (hs432 : ¬ (0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ)))
    (hs434 : ¬ (0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs436 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
  ·
    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
    have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
    have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
    have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
    exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs438 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
    ·
      have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
      have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
      exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs440 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ)
      ·
        have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
        have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
        have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
        exact tetra9 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs442 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ)
        ·
          by_cases hs443 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ)
          ·
            by_cases hs444 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ)
            ·
              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
              have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs446 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ)
              ·
                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs448 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                  have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                  exact tetra12 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs450 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                    have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs452 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                      have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                      have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                      exact tetra14 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                      have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
                      have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
                      exact tetra15 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs455 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ)
            ·
              by_cases hs456 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ)
              ·
                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs458 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                  have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                  exact tetra12 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs460 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                    have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs462 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                      have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                      have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                      exact tetra14 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                      have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
                      have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
                      exact tetra15 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs465 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                exact tetra12 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs467 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                ·
                  have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                  have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                  exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                  have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                  have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                  exact tetra14 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs470 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ)
          ·
            have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
            have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
            have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
            have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
            exact tetra14 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs472 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
            ·
              have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
              have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
              have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
              have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
              exact tetra12 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs474 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
              ·
                have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                exact tetra13 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                exact tetra14 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-43 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ)))
    (hs239 : ¬ (0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ)))
    (hs397 : ¬ (0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)))
    (hs423 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ))
    (hs424 : ¬ (0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)))
    (hs428 : ¬ (0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)))
    (hs432 : ¬ (0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ)))
    (hs434 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-43 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ)))
    (hs239 : ¬ (0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ)))
    (hs397 : ¬ (0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)))
    (hs423 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ))
    (hs424 : ¬ (0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)))
    (hs428 : ¬ (0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)))
    (hs432 : ¬ (0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ)))
    (hs434 : ¬ (0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ))),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10
