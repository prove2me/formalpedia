-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10.coverage_part2
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:29:57.937383+00:00
-- url     : https://prove2.me/submissions/b436919c-967b-4c88-98c4-bef23ff793bb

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
import Theorems.hex_8b.hex_a4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra2
import Theorems.hex_48.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra3
import Theorems.hex_15.hex_19.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra4
import Theorems.hex_0b.hex_3f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra5
import Theorems.hex_40.hex_9a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell10_tetra6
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
    (hs1 : 0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ))
    (hs2 : 0 ≤ (2491 / 1672 : ℝ) * a + (-100 / 19 : ℝ) * b + (10 / 3 : ℝ) * m + (-823 / 5016 : ℝ))
    (hs3 : ¬ (0 ≤ (-389 / 88 : ℝ) * a + (-10 / 3 : ℝ) * m + (1105 / 264 : ℝ)))
    (hs5 : ¬ (0 ≤ (-95195 / 34496 : ℝ) * a + (-575 / 98 : ℝ) * b + (75 / 196 : ℝ) * m + (138077 / 34496 : ℝ)))
    (hs7 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs8 : 0 ≤ (-1225 / 66 : ℝ) * a + (-100 / 3 : ℝ) * b + (1681 / 66 : ℝ)
  ·
    have hq0 : 0 ≤ (125 / 22 : ℝ) * a + (-75 / 22 : ℝ) := by linarith
    have hq1 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ) := by linarith
    have hq2 : 0 ≤ (-1225 / 66 : ℝ) * a + (-100 / 3 : ℝ) * b + (1681 / 66 : ℝ) := by linarith
    have hq3 : 0 ≤ (2379875 / 148038 : ℝ) * a + (230000 / 6729 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-3451925 / 148038 : ℝ) := by linarith
    exact tetra2 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs10 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)
    ·
      by_cases hs11 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ)
      ·
        have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
        have hq1 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ) := by linarith
        have hq2 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ) := by linarith
        have hq3 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ) := by linarith
        exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs13 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ)
        ·
          have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
          have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
          have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
          have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs15 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ)
          ·
            have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
            have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs17 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
            ·
              by_cases hs18 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
              ·
                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs20 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                ·
                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                  exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs22 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                    have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs25 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
              ·
                by_cases hs26 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                  have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs28 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                    have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs31 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                ·
                  have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                  have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                  exact tetra10 a b m hq0 hq1 hq2 hq3
    ·
      have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
      have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
      exact tetra8 a b m hq0 hq1 hq2 hq3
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
    (hs1 : 0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ))
    (hs2 : 0 ≤ (2491 / 1672 : ℝ) * a + (-100 / 19 : ℝ) * b + (10 / 3 : ℝ) * m + (-823 / 5016 : ℝ))
    (hs3 : ¬ (0 ≤ (-389 / 88 : ℝ) * a + (-10 / 3 : ℝ) * m + (1105 / 264 : ℝ)))
    (hs5 : ¬ (0 ≤ (-95195 / 34496 : ℝ) * a + (-575 / 98 : ℝ) * b + (75 / 196 : ℝ) * m + (138077 / 34496 : ℝ)))
    (hs7 : ¬ (0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs35 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)
  ·
    by_cases hs36 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ)
    ·
      have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
      have hq1 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ) := by linarith
      have hq2 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ) := by linarith
      have hq3 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ) := by linarith
      exact tetra3 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs38 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ)
      ·
        have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
        have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
        have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
        have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
        exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs40 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ)
        ·
          by_cases hs41 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
          ·
            have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
            have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs43 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
            ·
              have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
              have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
              have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
              have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs45 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
              ·
                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs47 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                ·
                  have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                  have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                  exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs50 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
          ·
            have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
            have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
            have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs52 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
            ·
              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
              have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs54 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs57 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ)
    ·
      have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
      have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
      have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
      have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
      exact tetra4 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs59 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ)
      ·
        by_cases hs60 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
        ·
          have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
          have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs62 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
          ·
            have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
            have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
            have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs64 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
            ·
              have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
              have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
              have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs66 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs69 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
        ·
          by_cases hs70 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
          ·
            have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
            have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
            have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs72 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
            ·
              have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
              have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
              have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs74 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs77 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
          ·
            have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
            have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
            have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs79 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
            ·
              have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
              have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
              have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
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
    (hs1 : 0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ))
    (hs2 : 0 ≤ (2491 / 1672 : ℝ) * a + (-100 / 19 : ℝ) * b + (10 / 3 : ℝ) * m + (-823 / 5016 : ℝ))
    (hs3 : ¬ (0 ≤ (-389 / 88 : ℝ) * a + (-10 / 3 : ℝ) * m + (1105 / 264 : ℝ)))
    (hs5 : ¬ (0 ≤ (-95195 / 34496 : ℝ) * a + (-575 / 98 : ℝ) * b + (75 / 196 : ℝ) * m + (138077 / 34496 : ℝ)))
    (hs7 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)),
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
    (hs1 : 0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ))
    (hs2 : 0 ≤ (2491 / 1672 : ℝ) * a + (-100 / 19 : ℝ) * b + (10 / 3 : ℝ) * m + (-823 / 5016 : ℝ))
    (hs3 : ¬ (0 ≤ (-389 / 88 : ℝ) * a + (-10 / 3 : ℝ) * m + (1105 / 264 : ℝ)))
    (hs5 : ¬ (0 ≤ (-95195 / 34496 : ℝ) * a + (-575 / 98 : ℝ) * b + (75 / 196 : ℝ) * m + (138077 / 34496 : ℝ)))
    (hs7 : ¬ (0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ))),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10
