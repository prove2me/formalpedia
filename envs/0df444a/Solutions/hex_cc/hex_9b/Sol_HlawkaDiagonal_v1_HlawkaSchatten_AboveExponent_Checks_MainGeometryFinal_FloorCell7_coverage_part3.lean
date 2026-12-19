-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7.coverage_part3
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:50:59.585476+00:00
-- url     : https://prove2.me/submissions/e6873d55-9bb5-4545-aeae-383f876a60e3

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
import Theorems.hex_c8.hex_d7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra1
import Theorems.hex_a9.hex_03.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra2
import Theorems.hex_db.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra3
import Theorems.hex_cf.hex_1a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra4
import Theorems.hex_aa.hex_ac.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra6
import Theorems.hex_be.hex_4b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell7_tetra8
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
    (hs1 : ¬ (0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ)))
    (hs141 : 0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs142 : 0 ≤ (-50 / 9 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 3 : ℝ)
  ·
    by_cases hs143 : 0 ≤ (125 / 144 : ℝ) * a + (275 / 24 : ℝ) * b + (-625 / 76 : ℝ) * m + (-347 / 48 : ℝ)
    ·
      have hq0 : 0 ≤ (175 / 12 : ℝ) * a + (-49 / 4 : ℝ) := by linarith
      have hq1 : 0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ) := by linarith
      have hq2 : 0 ≤ (-50 / 9 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 3 : ℝ) := by linarith
      have hq3 : 0 ≤ (125 / 144 : ℝ) * a + (275 / 24 : ℝ) * b + (-625 / 76 : ℝ) * m + (-347 / 48 : ℝ) := by linarith
      exact tetra1 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs145 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)
      ·
        have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
        exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs147 : 0 ≤ (-50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (61 / 11 : ℝ)
        ·
          have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-450 / 143 : ℝ) * b + (1250 / 209 : ℝ) * m + (3571 / 572 : ℝ) := by linarith
          have hq3 : 0 ≤ (-50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (61 / 11 : ℝ) := by linarith
          exact tetra3 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
  ·
    have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
    have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
    exact tetra6 a b m hq0 hq1 hq2 hq3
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
    (hs1 : ¬ (0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ)))
    (hs141 : ¬ (0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ)))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs151 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)
  ·
    by_cases hs152 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
    ·
      by_cases hs153 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
      ·
        have hq0 : 0 ≤ (-175 / 16 : ℝ) * a + (175 / 16 : ℝ) := by linarith
        have hq1 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ) := by linarith
        have hq2 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
        have hq3 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
        exact tetra2 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
        exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
      have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
      have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
      have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
      exact tetra8 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs157 : 0 ≤ (-25 / 4 : ℝ) * a + (-450 / 143 : ℝ) * b + (1250 / 209 : ℝ) * m + (3571 / 572 : ℝ)
    ·
      by_cases hs158 : 0 ≤ (-50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (61 / 11 : ℝ)
      ·
        have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-450 / 143 : ℝ) * b + (1250 / 209 : ℝ) * m + (3571 / 572 : ℝ) := by linarith
        have hq3 : 0 ≤ (-50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (61 / 11 : ℝ) := by linarith
        exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
        exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs161 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ)
      ·
        have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
        have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
        have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
        exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
        have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
        have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
        exact tetra8 a b m hq0 hq1 hq2 hq3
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
    (hs1 : ¬ (0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ)))
    (hs141 : 0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ)),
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
    (hs1 : ¬ (0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ)))
    (hs141 : ¬ (0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ))),
∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7
