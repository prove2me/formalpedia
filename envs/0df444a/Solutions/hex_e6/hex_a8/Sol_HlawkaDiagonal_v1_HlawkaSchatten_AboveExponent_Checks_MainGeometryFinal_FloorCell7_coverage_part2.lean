-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7.coverage_part2
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:51:50.625481+00:00
-- url     : https://prove2.me/submissions/d28a64c5-6592-44ea-843b-d439c92573b6

import Definitions.hex_dc.hex_a3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_FloorCell7Final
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
import Theorems.hex_a9.hex_03.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra2
import Theorems.hex_cf.hex_1a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra4
import Theorems.hex_f4.hex_fe.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra5
import Theorems.hex_aa.hex_ac.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra6
import Theorems.hex_19.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra7
import Theorems.hex_be.hex_4b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra8
import Theorems.hex_70.hex_88.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ))
    (hs2 : ¬ (0 ≤ (-125 / 198 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 209 : ℝ) * m + (347 / 66 : ℝ)))
    (hs38 : ¬ (0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ)))
    (hs82 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs83 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
  ·
    by_cases hs84 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
    ·
      have hq0 : 0 ≤ (-175 / 16 : ℝ) * a + (175 / 16 : ℝ) := by linarith
      have hq1 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ) := by linarith
      have hq2 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
      have hq3 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
      exact tetra2 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs86 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
      ·
        have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
        exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs88 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ)
        ·
          have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs90 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
          ·
            by_cases hs91 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ)
            ·
              have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
              have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
              have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs95 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
    ·
      have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
      have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
      have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
      have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
      exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs97 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ)
      ·
        have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
        have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
        have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
        exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs99 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ)
        ·
          by_cases hs100 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
          ·
            by_cases hs101 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ)
            ·
              have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
              have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs103 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ)
              ·
                have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs105 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ)
                ·
                  have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs107 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                    have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                    have hq1 : 0 ≤ (475 / 52 : ℝ) * a + (75 / 26 : ℝ) * b + (-1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                    have hq2 : 0 ≤ (575 / 39 : ℝ) * a + (-25 / 13 : ℝ) * b + (-12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-2675 / 156 : ℝ) * a + (75 / 13 : ℝ) * b + (5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
            have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
            have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs111 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ)
          ·
            by_cases hs112 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ)
            ·
              have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
              have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs114 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ)
              ·
                have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs116 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ)
                ·
                  have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                  have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                  have hq1 : 0 ≤ (475 / 52 : ℝ) * a + (75 / 26 : ℝ) * b + (-1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                  have hq2 : 0 ≤ (575 / 39 : ℝ) * a + (-25 / 13 : ℝ) * b + (-12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-2675 / 156 : ℝ) * a + (75 / 13 : ℝ) * b + (5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs119 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ)
            ·
              have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
              have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs121 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ)
              ·
                have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                have hq1 : 0 ≤ (475 / 52 : ℝ) * a + (75 / 26 : ℝ) * b + (-1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                have hq2 : 0 ≤ (575 / 39 : ℝ) * a + (-25 / 13 : ℝ) * b + (-12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                have hq3 : 0 ≤ (-2675 / 156 : ℝ) * a + (75 / 13 : ℝ) * b + (5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ))
    (hs2 : ¬ (0 ≤ (-125 / 198 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 209 : ℝ) * m + (347 / 66 : ℝ)))
    (hs38 : ¬ (0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ)))
    (hs82 : ¬ (0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs124 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
  ·
    have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
    have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
    have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
    have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
    exact tetra8 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs126 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ)
    ·
      have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
      have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
      have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
      exact tetra4 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs128 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ)
      ·
        have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
        have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
        have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
        exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs130 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ)
        ·
          have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs132 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ)
          ·
            by_cases hs133 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ)
            ·
              have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
              have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs135 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ)
              ·
                have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                have hq1 : 0 ≤ (475 / 52 : ℝ) * a + (75 / 26 : ℝ) * b + (-1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                have hq2 : 0 ≤ (575 / 39 : ℝ) * a + (-25 / 13 : ℝ) * b + (-12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                have hq3 : 0 ≤ (-2675 / 156 : ℝ) * a + (75 / 13 : ℝ) * b + (5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs138 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ)
            ·
              have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
              have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
              have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
              have hq1 : 0 ≤ (475 / 52 : ℝ) * a + (75 / 26 : ℝ) * b + (-1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
              have hq2 : 0 ≤ (575 / 39 : ℝ) * a + (-25 / 13 : ℝ) * b + (-12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
              have hq3 : 0 ≤ (-2675 / 156 : ℝ) * a + (75 / 13 : ℝ) * b + (5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ))
    (hs2 : ¬ (0 ≤ (-125 / 198 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 209 : ℝ) * m + (347 / 66 : ℝ)))
    (hs38 : ¬ (0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ)))
    (hs82 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)),
∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ))
    (hs2 : ¬ (0 ≤ (-125 / 198 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 209 : ℝ) * m + (347 / 66 : ℝ)))
    (hs38 : ¬ (0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ)))
    (hs82 : ¬ (0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ))),
∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7
