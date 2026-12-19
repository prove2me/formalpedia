-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9.coverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:48:06.242129+00:00
-- url     : https://prove2.me/submissions/19cb7533-ec70-46a8-885f-8a71c29ac700

import Definitions.hex_0f.hex_e1.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell9DataSplitV1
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
import Theorems.hex_9a.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart000
import Theorems.hex_11.hex_52.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart001
import Theorems.hex_d0.hex_85.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart002
import Theorems.hex_c4.hex_52.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart003
import Theorems.hex_11.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart004
import Theorems.hex_ad.hex_b9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart005
import Theorems.hex_e9.hex_cb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart006
import Theorems.hex_46.hex_0d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_coveragePart007
import Theorems.hex_77.hex_46.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra1
import Theorems.hex_9e.hex_6c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell9_tetra2
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9

set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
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
    : ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-8588 / 1991 : ℝ) * a + (2500 / 543 : ℝ) * b + (-950 / 543 : ℝ) * m + (98192 / 29865 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (302275 / 17919 : ℝ) * a + (-2500 / 543 : ℝ) * b + (10000 / 543 : ℝ) * m + (-104455 / 5973 : ℝ)
    ·
      exact coveragePart000 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
    ·
      exact coveragePart001 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs2
  ·
    by_cases hs249 : 0 ≤ (113 / 330 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) * m + (-2539 / 1650 : ℝ)
    ·
      by_cases hs250 : 0 ≤ (-1453 / 792 : ℝ) * a + (-25 / 6 : ℝ) * b + (2773 / 1320 : ℝ)
      ·
        by_cases hs251 : 0 ≤ (-12091 / 3960 : ℝ) * a + (5 / 6 : ℝ) * b + (-10 / 3 : ℝ) * m + (20891 / 6600 : ℝ)
        ·
          have hq0 : 0 ≤ (50 / 11 : ℝ) * a + (-30 / 11 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (113 / 330 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) * m + (-2539 / 1650 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-1453 / 792 : ℝ) * a + (-25 / 6 : ℝ) * b + (2773 / 1320 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-12091 / 3960 : ℝ) * a + (5 / 6 : ℝ) * b + (-10 / 3 : ℝ) * m + (20891 / 6600 : ℝ) := by first | assumption | linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs253 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ)
          ·
            have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (38939 / 10683 : ℝ) * a + (-3450 / 1187 : ℝ) * m + (-24656 / 10683 : ℝ) := by first | assumption | linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs255 : 0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ)
            ·
              exact coveragePart002 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs251 hs253 hs255
            ·
              exact coveragePart003 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250 hs251 hs253 hs255
      ·
        exact coveragePart004 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs250
    ·
      by_cases hs633 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ)
      ·
        by_cases hs634 : 0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ)
        ·
          have hq0 : 0 ≤ (-50 / 9 : ℝ) * a + (50 / 9 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (6764 / 1467 : ℝ) * a + (2500 / 163 : ℝ) * b + (-950 / 163 : ℝ) * m + (-6764 / 1467 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (-4701875 / 1741329 : ℝ) * a + (-2500 / 163 : ℝ) * b + (1690000 / 193481 : ℝ) * m + (4115075 / 1741329 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (38939 / 10683 : ℝ) * a + (-3450 / 1187 : ℝ) * m + (-24656 / 10683 : ℝ) := by first | assumption | linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs636 : 0 ≤ (1087 / 486 : ℝ) * a + (50 / 27 : ℝ) * b + (50 / 27 : ℝ) * m + (-1231 / 486 : ℝ)
          ·
            exact coveragePart005 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs633 hs634 hs636
          ·
            exact coveragePart006 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs633 hs634 hs636
      ·
        exact coveragePart007 a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs1 hs249 hs633
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell9
