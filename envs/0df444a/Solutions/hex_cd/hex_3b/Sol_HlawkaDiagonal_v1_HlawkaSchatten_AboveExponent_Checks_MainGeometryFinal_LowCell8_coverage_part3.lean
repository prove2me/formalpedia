-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell8.coverage_part3
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:16:00.001624+00:00
-- url     : https://prove2.me/submissions/4218d639-5175-410a-9d47-f93fa5e1fd9c

import Definitions.hex_4e.hex_5d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell8Final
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
import Theorems.hex_cf.hex_17.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra10
import Theorems.hex_df.hex_a7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra2
import Theorems.hex_3e.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra3
import Theorems.hex_2f.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra4
import Theorems.hex_b0.hex_02.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra5
import Theorems.hex_41.hex_69.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra6
import Theorems.hex_11.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra7
import Theorems.hex_68.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra8
import Theorems.hex_d6.hex_a1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell8_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell8
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (682180 / 70707 : ℝ) * a + (2500 / 1443 : ℝ) * b + (-950 / 1443 : ℝ) * m + (-390688 / 70707 : ℝ)))
    (hs85 : ¬ (0 ≤ (7544 / 1617 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-27532 / 8085 : ℝ)))
    (hs105 : 0 ≤ (163921 / 11760 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (-58561 / 7350 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs106 : 0 ≤ (6018 / 245 : ℝ) * a + (-5 : ℝ) * b + (-14379 / 1225 : ℝ)
  ·
    by_cases hs107 : 0 ≤ (-7451 / 336 : ℝ) * a + (575 / 96 : ℝ) * b + (-125 / 48 : ℝ) * m + (2291 / 210 : ℝ)
    ·
      have hq0 : 0 ≤ (-800 / 49 : ℝ) * a + (480 / 49 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (163921 / 11760 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (-58561 / 7350 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (6018 / 245 : ℝ) * a + (-5 : ℝ) * b + (-14379 / 1225 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (-7451 / 336 : ℝ) * a + (575 / 96 : ℝ) * b + (-125 / 48 : ℝ) * m + (2291 / 210 : ℝ) := by first | assumption | linarith
      exact tetra2 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs109 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ)
      ·
        by_cases hs110 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ)
        ·
          have hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ) := by first | assumption | linarith
          exact tetra3 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs112 : 0 ≤ (-950 / 1443 : ℝ) * a + (2500 / 1443 : ℝ) * b + (1497875 / 492063 : ℝ) * m + (-1028179 / 984126 : ℝ)
          ·
            have hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-950 / 1443 : ℝ) * a + (2500 / 1443 : ℝ) * b + (1497875 / 492063 : ℝ) * m + (-1028179 / 984126 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-50 / 3 : ℝ) * a + (6125 / 1023 : ℝ) * m + (14825 / 2046 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (25000 / 1443 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (-1558000 / 492063 : ℝ) * m + (-3886820 / 492063 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-76000 / 72873 : ℝ) * a + (200000 / 72873 : ℝ) * b + (-76000 / 72873 : ℝ) * m + (76000 / 72873 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (997000 / 72873 : ℝ) * a + (572500 / 72873 : ℝ) * b + (997000 / 72873 : ℝ) * m + (-997000 / 72873 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-3410900 / 218619 : ℝ) * a + (-612500 / 218619 : ℝ) * b + (232750 / 218619 : ℝ) * m + (1953440 / 218619 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (647900 / 218619 : ℝ) * a + (-1705000 / 218619 : ℝ) * b + (-2995750 / 218619 : ℝ) * m + (1028179 / 218619 : ℝ) := by first | assumption | linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs115 : 0 ≤ (-950 / 1443 : ℝ) * a + (2500 / 1443 : ℝ) * b + (1497875 / 492063 : ℝ) * m + (-1028179 / 984126 : ℝ)
        ·
          by_cases hs116 : 0 ≤ (25000 / 1443 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (-1558000 / 492063 : ℝ) * m + (-3886820 / 492063 : ℝ)
          ·
            have hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-950 / 1443 : ℝ) * a + (2500 / 1443 : ℝ) * b + (1497875 / 492063 : ℝ) * m + (-1028179 / 984126 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-50 / 3 : ℝ) * a + (6125 / 1023 : ℝ) * m + (14825 / 2046 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (25000 / 1443 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (-1558000 / 492063 : ℝ) * m + (-3886820 / 492063 : ℝ) := by first | assumption | linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs118 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
            ·
              have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs120 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ)
              ·
                have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-60180 / 4793 : ℝ) * a + (12250 / 4793 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ) := by first | assumption | linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs122 : 0 ≤ (530900 / 22923 : ℝ) * a + (446000 / 22923 : ℝ) * b + (912950 / 22923 : ℝ) * m + (-683720 / 22923 : ℝ)
                ·
                  have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-199400 / 22923 : ℝ) * a + (-114500 / 22923 : ℝ) * b + (-199400 / 22923 : ℝ) * m + (199400 / 22923 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (530900 / 22923 : ℝ) * a + (446000 / 22923 : ℝ) * b + (912950 / 22923 : ℝ) * m + (-683720 / 22923 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-170500 / 7641 : ℝ) * a + (-170500 / 7641 : ℝ) * b + (-297850 / 7641 : ℝ) * m + (229081 / 7641 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-377200 / 84051 : ℝ) * a + (-122500 / 84051 : ℝ) * b + (-122500 / 84051 : ℝ) * m + (275320 / 84051 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-43895 / 84051 : ℝ) * a + (-336800 / 84051 : ℝ) * b + (-253345 / 168102 : ℝ) * m + (161057 / 84051 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-26545 / 9339 : ℝ) * a + (-22300 / 9339 : ℝ) * b + (-91295 / 18678 : ℝ) * m + (34186 / 9339 : ℝ) := by first | assumption | linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs125 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
          ·
            have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs127 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ)
            ·
              have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-60180 / 4793 : ℝ) * a + (12250 / 4793 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs129 : 0 ≤ (-199400 / 22923 : ℝ) * a + (-114500 / 22923 : ℝ) * b + (-199400 / 22923 : ℝ) * m + (199400 / 22923 : ℝ)
              ·
                by_cases hs130 : 0 ≤ (530900 / 22923 : ℝ) * a + (446000 / 22923 : ℝ) * b + (912950 / 22923 : ℝ) * m + (-683720 / 22923 : ℝ)
                ·
                  have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-199400 / 22923 : ℝ) * a + (-114500 / 22923 : ℝ) * b + (-199400 / 22923 : ℝ) * m + (199400 / 22923 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (530900 / 22923 : ℝ) * a + (446000 / 22923 : ℝ) * b + (912950 / 22923 : ℝ) * m + (-683720 / 22923 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-170500 / 7641 : ℝ) * a + (-170500 / 7641 : ℝ) * b + (-297850 / 7641 : ℝ) * m + (229081 / 7641 : ℝ) := by first | assumption | linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-377200 / 84051 : ℝ) * a + (-122500 / 84051 : ℝ) * b + (-122500 / 84051 : ℝ) * m + (275320 / 84051 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-43895 / 84051 : ℝ) * a + (-336800 / 84051 : ℝ) * b + (-253345 / 168102 : ℝ) * m + (161057 / 84051 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-26545 / 9339 : ℝ) * a + (-22300 / 9339 : ℝ) * b + (-91295 / 18678 : ℝ) * m + (34186 / 9339 : ℝ) := by first | assumption | linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-76000 / 72873 : ℝ) * a + (200000 / 72873 : ℝ) * b + (-76000 / 72873 : ℝ) * m + (76000 / 72873 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (997000 / 72873 : ℝ) * a + (572500 / 72873 : ℝ) * b + (997000 / 72873 : ℝ) * m + (-997000 / 72873 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-3410900 / 218619 : ℝ) * a + (-612500 / 218619 : ℝ) * b + (232750 / 218619 : ℝ) * m + (1953440 / 218619 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (647900 / 218619 : ℝ) * a + (-1705000 / 218619 : ℝ) * b + (-2995750 / 218619 : ℝ) * m + (1028179 / 218619 : ℝ) := by first | assumption | linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
  ·
    have hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ) := by first | assumption | linarith
    exact tetra3 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (682180 / 70707 : ℝ) * a + (2500 / 1443 : ℝ) * b + (-950 / 1443 : ℝ) * m + (-390688 / 70707 : ℝ)))
    (hs85 : ¬ (0 ≤ (7544 / 1617 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-27532 / 8085 : ℝ)))
    (hs105 : ¬ (0 ≤ (163921 / 11760 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (-58561 / 7350 : ℝ)))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs135 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ)
  ·
    by_cases hs136 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ)
    ·
      have hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ) := by first | assumption | linarith
      exact tetra3 a b m hq0 hq1 hq2 hq3
    ·
      have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
      exact tetra5 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs139 : 0 ≤ (-950 / 1443 : ℝ) * a + (2500 / 1443 : ℝ) * b + (1497875 / 492063 : ℝ) * m + (-1028179 / 984126 : ℝ)
    ·
      by_cases hs140 : 0 ≤ (25000 / 1443 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (-1558000 / 492063 : ℝ) * m + (-3886820 / 492063 : ℝ)
      ·
        have hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-950 / 1443 : ℝ) * a + (2500 / 1443 : ℝ) * b + (1497875 / 492063 : ℝ) * m + (-1028179 / 984126 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-50 / 3 : ℝ) * a + (6125 / 1023 : ℝ) * m + (14825 / 2046 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (25000 / 1443 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (-1558000 / 492063 : ℝ) * m + (-3886820 / 492063 : ℝ) := by first | assumption | linarith
        exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs142 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
        ·
          have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs144 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ)
          ·
            by_cases hs145 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ)
            ·
              have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-60180 / 4793 : ℝ) * a + (12250 / 4793 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ) := by first | assumption | linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs147 : 0 ≤ (530900 / 22923 : ℝ) * a + (446000 / 22923 : ℝ) * b + (912950 / 22923 : ℝ) * m + (-683720 / 22923 : ℝ)
              ·
                have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-199400 / 22923 : ℝ) * a + (-114500 / 22923 : ℝ) * b + (-199400 / 22923 : ℝ) * m + (199400 / 22923 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (530900 / 22923 : ℝ) * a + (446000 / 22923 : ℝ) * b + (912950 / 22923 : ℝ) * m + (-683720 / 22923 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-170500 / 7641 : ℝ) * a + (-170500 / 7641 : ℝ) * b + (-297850 / 7641 : ℝ) * m + (229081 / 7641 : ℝ) := by first | assumption | linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs149 : 0 ≤ (-43895 / 84051 : ℝ) * a + (-336800 / 84051 : ℝ) * b + (-253345 / 168102 : ℝ) * m + (161057 / 84051 : ℝ)
                ·
                  have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-377200 / 84051 : ℝ) * a + (-122500 / 84051 : ℝ) * b + (-122500 / 84051 : ℝ) * m + (275320 / 84051 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-43895 / 84051 : ℝ) * a + (-336800 / 84051 : ℝ) * b + (-253345 / 168102 : ℝ) * m + (161057 / 84051 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-26545 / 9339 : ℝ) * a + (-22300 / 9339 : ℝ) * b + (-91295 / 18678 : ℝ) * m + (34186 / 9339 : ℝ) := by first | assumption | linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (-96500 / 19527 : ℝ) * a + (-96500 / 19527 : ℝ) * b + (-2350 / 849 : ℝ) * m + (96500 / 19527 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (-11230 / 2547 : ℝ) * a + (-36700 / 2547 : ℝ) * b + (-23965 / 2547 : ℝ) * m + (23965 / 2547 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (87790 / 58581 : ℝ) * a + (673600 / 58581 : ℝ) * b + (11015 / 2547 : ℝ) * m + (-322114 / 58581 : ℝ) := by first | assumption | linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs152 : 0 ≤ (530900 / 22923 : ℝ) * a + (446000 / 22923 : ℝ) * b + (912950 / 22923 : ℝ) * m + (-683720 / 22923 : ℝ)
            ·
              have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-199400 / 22923 : ℝ) * a + (-114500 / 22923 : ℝ) * b + (-199400 / 22923 : ℝ) * m + (199400 / 22923 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (530900 / 22923 : ℝ) * a + (446000 / 22923 : ℝ) * b + (912950 / 22923 : ℝ) * m + (-683720 / 22923 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-170500 / 7641 : ℝ) * a + (-170500 / 7641 : ℝ) * b + (-297850 / 7641 : ℝ) * m + (229081 / 7641 : ℝ) := by first | assumption | linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-377200 / 84051 : ℝ) * a + (-122500 / 84051 : ℝ) * b + (-122500 / 84051 : ℝ) * m + (275320 / 84051 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-43895 / 84051 : ℝ) * a + (-336800 / 84051 : ℝ) * b + (-253345 / 168102 : ℝ) * m + (161057 / 84051 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-26545 / 9339 : ℝ) * a + (-22300 / 9339 : ℝ) * b + (-91295 / 18678 : ℝ) * m + (34186 / 9339 : ℝ) := by first | assumption | linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs155 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
      ·
        have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ) := by first | assumption | linarith
        exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs157 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ)
        ·
          by_cases hs158 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ)
          ·
            have hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-60180 / 4793 : ℝ) * a + (12250 / 4793 : ℝ) * b + (6 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ) := by first | assumption | linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs160 : 0 ≤ (530900 / 22923 : ℝ) * a + (446000 / 22923 : ℝ) * b + (912950 / 22923 : ℝ) * m + (-683720 / 22923 : ℝ)
            ·
              have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-199400 / 22923 : ℝ) * a + (-114500 / 22923 : ℝ) * b + (-199400 / 22923 : ℝ) * m + (199400 / 22923 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (530900 / 22923 : ℝ) * a + (446000 / 22923 : ℝ) * b + (912950 / 22923 : ℝ) * m + (-683720 / 22923 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-170500 / 7641 : ℝ) * a + (-170500 / 7641 : ℝ) * b + (-297850 / 7641 : ℝ) * m + (229081 / 7641 : ℝ) := by first | assumption | linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs162 : 0 ≤ (-43895 / 84051 : ℝ) * a + (-336800 / 84051 : ℝ) * b + (-253345 / 168102 : ℝ) * m + (161057 / 84051 : ℝ)
              ·
                have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-377200 / 84051 : ℝ) * a + (-122500 / 84051 : ℝ) * b + (-122500 / 84051 : ℝ) * m + (275320 / 84051 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-43895 / 84051 : ℝ) * a + (-336800 / 84051 : ℝ) * b + (-253345 / 168102 : ℝ) * m + (161057 / 84051 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-26545 / 9339 : ℝ) * a + (-22300 / 9339 : ℝ) * b + (-91295 / 18678 : ℝ) * m + (34186 / 9339 : ℝ) := by first | assumption | linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (-96500 / 19527 : ℝ) * a + (-96500 / 19527 : ℝ) * b + (-2350 / 849 : ℝ) * m + (96500 / 19527 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-11230 / 2547 : ℝ) * a + (-36700 / 2547 : ℝ) * b + (-23965 / 2547 : ℝ) * m + (23965 / 2547 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (87790 / 58581 : ℝ) * a + (673600 / 58581 : ℝ) * b + (11015 / 2547 : ℝ) * m + (-322114 / 58581 : ℝ) := by first | assumption | linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs165 : 0 ≤ (530900 / 22923 : ℝ) * a + (446000 / 22923 : ℝ) * b + (912950 / 22923 : ℝ) * m + (-683720 / 22923 : ℝ)
          ·
            have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-199400 / 22923 : ℝ) * a + (-114500 / 22923 : ℝ) * b + (-199400 / 22923 : ℝ) * m + (199400 / 22923 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (530900 / 22923 : ℝ) * a + (446000 / 22923 : ℝ) * b + (912950 / 22923 : ℝ) * m + (-683720 / 22923 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-170500 / 7641 : ℝ) * a + (-170500 / 7641 : ℝ) * b + (-297850 / 7641 : ℝ) * m + (229081 / 7641 : ℝ) := by first | assumption | linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs167 : 0 ≤ (-43895 / 84051 : ℝ) * a + (-336800 / 84051 : ℝ) * b + (-253345 / 168102 : ℝ) * m + (161057 / 84051 : ℝ)
            ·
              have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-377200 / 84051 : ℝ) * a + (-122500 / 84051 : ℝ) * b + (-122500 / 84051 : ℝ) * m + (275320 / 84051 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-43895 / 84051 : ℝ) * a + (-336800 / 84051 : ℝ) * b + (-253345 / 168102 : ℝ) * m + (161057 / 84051 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (-26545 / 9339 : ℝ) * a + (-22300 / 9339 : ℝ) * b + (-91295 / 18678 : ℝ) * m + (34186 / 9339 : ℝ) := by first | assumption | linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (-96500 / 19527 : ℝ) * a + (-96500 / 19527 : ℝ) * b + (-2350 / 849 : ℝ) * m + (96500 / 19527 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-11230 / 2547 : ℝ) * a + (-36700 / 2547 : ℝ) * b + (-23965 / 2547 : ℝ) * m + (23965 / 2547 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (87790 / 58581 : ℝ) * a + (673600 / 58581 : ℝ) * b + (11015 / 2547 : ℝ) * m + (-322114 / 58581 : ℝ) := by first | assumption | linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (682180 / 70707 : ℝ) * a + (2500 / 1443 : ℝ) * b + (-950 / 1443 : ℝ) * m + (-390688 / 70707 : ℝ)))
    (hs85 : ¬ (0 ≤ (7544 / 1617 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-27532 / 8085 : ℝ)))
    (hs105 : 0 ≤ (163921 / 11760 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (-58561 / 7350 : ℝ)),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (682180 / 70707 : ℝ) * a + (2500 / 1443 : ℝ) * b + (-950 / 1443 : ℝ) * m + (-390688 / 70707 : ℝ)))
    (hs85 : ¬ (0 ≤ (7544 / 1617 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-27532 / 8085 : ℝ)))
    (hs105 : ¬ (0 ≤ (163921 / 11760 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (-58561 / 7350 : ℝ))),
∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell8
