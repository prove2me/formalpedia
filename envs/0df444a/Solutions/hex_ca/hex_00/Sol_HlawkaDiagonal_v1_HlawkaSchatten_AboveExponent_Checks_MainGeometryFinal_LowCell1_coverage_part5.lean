-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1.coverage_part5
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:27:26.304925+00:00
-- url     : https://prove2.me/submissions/37e8df01-9c8b-48b5-a618-b7b47bab977c

import Definitions.hex_bf.hex_8c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell1Final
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
import Theorems.hex_e6.hex_75.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra10
import Theorems.hex_b3.hex_00.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra11
import Theorems.hex_85.hex_0a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra12
import Theorems.hex_96.hex_82.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra13
import Theorems.hex_20.hex_f7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra14
import Theorems.hex_15.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra15
import Theorems.hex_6e.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra8
import Theorems.hex_0c.hex_60.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell1_tetra9
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ))
    (hs2 : ¬ (0 ≤ (81968 / 4275 : ℝ) * a + (-500 / 171 : ℝ) * b + (100 / 9 : ℝ) * m + (-1738988 / 106875 : ℝ)))
    (hs48 : ¬ (0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ)))
    (hs74 : ¬ (0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ)))
    (hs76 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ))
    (hs77 : ¬ (0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ)))
    (hs79 : 0 ≤ (1902 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-42442 / 10625 : ℝ))
    (hs80 : ¬ (0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ)))
    (hs82 : ¬ (0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ)))
    (hs84 : ¬ (0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ)))
    (hs86 : ¬ (0 ≤ (-950 / 941 : ℝ) * a + (623500 / 189141 : ℝ) * b + (2500 / 941 : ℝ) * m + (-118541 / 189141 : ℝ)))
    (hs88 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs89 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ)
  ·
    have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ) := by first | assumption | linarith
    exact tetra8 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs91 : 0 ≤ (-5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (42031 / 13430 : ℝ)
    ·
      have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (-10 / 7 : ℝ) * a + (500 / 133 : ℝ) * b + (447500 / 178619 : ℝ) * m + (-48613 / 127585 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (42031 / 13430 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (45 / 7 : ℝ) * a + (-500 / 133 : ℝ) * b + (-1875 / 10507 : ℝ) * m + (-58379 / 15010 : ℝ) := by first | assumption | linarith
      exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs93 : 0 ≤ (-9510 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (42442 / 6385 : ℝ)
      ·
        have hq0 : 0 ≤ (6250 / 1277 : ℝ) * a + (6250 / 1277 : ℝ) * b + (6250 / 1277 : ℝ) * m + (-6250 / 1277 : ℝ) := by first | assumption | linarith
        have hq1 : 0 ≤ (-9510 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (42442 / 6385 : ℝ) := by first | assumption | linarith
        have hq2 : 0 ≤ (23645 / 2554 : ℝ) * a + (-10175 / 5108 : ℝ) * b + (10875 / 2554 : ℝ) * m + (-95239 / 12770 : ℝ) := by first | assumption | linarith
        have hq3 : 0 ≤ (-17125 / 2554 : ℝ) * a + (-2325 / 5108 : ℝ) * b + (-17125 / 2554 : ℝ) * m + (17125 / 2554 : ℝ) := by first | assumption | linarith
        exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs95 : 0 ≤ (-38300 / 11493 : ℝ) * a + (-38300 / 11493 : ℝ) * b + (-2125 / 3831 : ℝ) * m + (38300 / 11493 : ℝ)
        ·
          have hq0 : 0 ≤ (6250 / 1277 : ℝ) * a + (6250 / 1277 : ℝ) * b + (6250 / 1277 : ℝ) * m + (-6250 / 1277 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-38300 / 11493 : ℝ) * a + (-38300 / 11493 : ℝ) * b + (-2125 / 3831 : ℝ) * m + (38300 / 11493 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (3260 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (-4807 / 6385 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-47290 / 11493 : ℝ) * a + (10175 / 11493 : ℝ) * b + (-7250 / 3831 : ℝ) * m + (190478 / 57465 : ℝ) := by first | assumption | linarith
          exact tetra11 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs97 : 0 ≤ (410710 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (-1421147 / 351335 : ℝ)
          ·
            by_cases hs98 : 0 ≤ (-547130 / 70267 : ℝ) * a + (515250 / 70267 : ℝ) * b + (506875 / 70267 : ℝ) * m + (838441 / 351335 : ℝ)
            ·
              have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (410710 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (-1421147 / 351335 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-547130 / 70267 : ℝ) * a + (515250 / 70267 : ℝ) * b + (506875 / 70267 : ℝ) * m + (838441 / 351335 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (255170 / 70267 : ℝ) * a + (-671500 / 70267 : ℝ) * b + (-447500 / 70267 : ℝ) * m + (340291 / 351335 : ℝ) := by first | assumption | linarith
              exact tetra12 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs100 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ)
              ·
                have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-291960 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (1178732 / 351335 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (547130 / 210801 : ℝ) * a + (-171750 / 70267 : ℝ) * b + (-506875 / 210801 : ℝ) * m + (-838441 / 1054005 : ℝ) := by first | assumption | linarith
                exact tetra13 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs102 : 0 ≤ (20040 / 13783 : ℝ) * a + (-48875 / 13783 : ℝ) * b + (-36250 / 13783 : ℝ) * m + (23847 / 68915 : ℝ)
                ·
                  have hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (766000 / 179179 : ℝ) * a + (766000 / 179179 : ℝ) * b + (127500 / 179179 : ℝ) * m + (-766000 / 179179 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (20040 / 13783 : ℝ) * a + (-48875 / 13783 : ℝ) * b + (-36250 / 13783 : ℝ) * m + (23847 / 68915 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-69570 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (282694 / 81445 : ℝ) := by first | assumption | linarith
                  exact tetra14 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (93320 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (-319999 / 81445 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (190950 / 16289 : ℝ) * a + (-623500 / 16289 : ℝ) * b + (-502500 / 16289 : ℝ) * m + (118541 / 16289 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-20040 / 1253 : ℝ) * a + (48875 / 1253 : ℝ) * b + (36250 / 1253 : ℝ) * m + (-23847 / 6265 : ℝ) := by first | assumption | linarith
                  exact tetra15 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs105 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ)
            ·
              have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-291960 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (1178732 / 351335 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (547130 / 210801 : ℝ) * a + (-171750 / 70267 : ℝ) * b + (-506875 / 210801 : ℝ) * m + (-838441 / 1054005 : ℝ) := by first | assumption | linarith
              exact tetra13 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs107 : 0 ≤ (20040 / 13783 : ℝ) * a + (-48875 / 13783 : ℝ) * b + (-36250 / 13783 : ℝ) * m + (23847 / 68915 : ℝ)
              ·
                have hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (766000 / 179179 : ℝ) * a + (766000 / 179179 : ℝ) * b + (127500 / 179179 : ℝ) * m + (-766000 / 179179 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (20040 / 13783 : ℝ) * a + (-48875 / 13783 : ℝ) * b + (-36250 / 13783 : ℝ) * m + (23847 / 68915 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-69570 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (282694 / 81445 : ℝ) := by first | assumption | linarith
                exact tetra14 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (93320 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (-319999 / 81445 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (190950 / 16289 : ℝ) * a + (-623500 / 16289 : ℝ) * b + (-502500 / 16289 : ℝ) * m + (118541 / 16289 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-20040 / 1253 : ℝ) * a + (48875 / 1253 : ℝ) * b + (36250 / 1253 : ℝ) * m + (-23847 / 6265 : ℝ) := by first | assumption | linarith
                exact tetra15 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ))
    (hs2 : ¬ (0 ≤ (81968 / 4275 : ℝ) * a + (-500 / 171 : ℝ) * b + (100 / 9 : ℝ) * m + (-1738988 / 106875 : ℝ)))
    (hs48 : ¬ (0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ)))
    (hs74 : ¬ (0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ)))
    (hs76 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ))
    (hs77 : ¬ (0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ)))
    (hs79 : 0 ≤ (1902 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-42442 / 10625 : ℝ))
    (hs80 : ¬ (0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ)))
    (hs82 : ¬ (0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ)))
    (hs84 : ¬ (0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ)))
    (hs86 : ¬ (0 ≤ (-950 / 941 : ℝ) * a + (623500 / 189141 : ℝ) * b + (2500 / 941 : ℝ) * m + (-118541 / 189141 : ℝ)))
    (hs88 : ¬ (0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ)))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs110 : 0 ≤ (-10 / 7 : ℝ) * a + (500 / 133 : ℝ) * b + (447500 / 178619 : ℝ) * m + (-48613 / 127585 : ℝ)
  ·
    by_cases hs111 : 0 ≤ (-5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (42031 / 13430 : ℝ)
    ·
      have hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ) := by first | assumption | linarith
      have hq1 : 0 ≤ (-10 / 7 : ℝ) * a + (500 / 133 : ℝ) * b + (447500 / 178619 : ℝ) * m + (-48613 / 127585 : ℝ) := by first | assumption | linarith
      have hq2 : 0 ≤ (-5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (42031 / 13430 : ℝ) := by first | assumption | linarith
      have hq3 : 0 ≤ (45 / 7 : ℝ) * a + (-500 / 133 : ℝ) * b + (-1875 / 10507 : ℝ) * m + (-58379 / 15010 : ℝ) := by first | assumption | linarith
      exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs113 : 0 ≤ (-9510 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (42442 / 6385 : ℝ)
      ·
        by_cases hs114 : 0 ≤ (23645 / 2554 : ℝ) * a + (-10175 / 5108 : ℝ) * b + (10875 / 2554 : ℝ) * m + (-95239 / 12770 : ℝ)
        ·
          have hq0 : 0 ≤ (6250 / 1277 : ℝ) * a + (6250 / 1277 : ℝ) * b + (6250 / 1277 : ℝ) * m + (-6250 / 1277 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-9510 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (42442 / 6385 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (23645 / 2554 : ℝ) * a + (-10175 / 5108 : ℝ) * b + (10875 / 2554 : ℝ) * m + (-95239 / 12770 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-17125 / 2554 : ℝ) * a + (-2325 / 5108 : ℝ) * b + (-17125 / 2554 : ℝ) * m + (17125 / 2554 : ℝ) := by first | assumption | linarith
          exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs116 : 0 ≤ (-38300 / 11493 : ℝ) * a + (-38300 / 11493 : ℝ) * b + (-2125 / 3831 : ℝ) * m + (38300 / 11493 : ℝ)
          ·
            have hq0 : 0 ≤ (6250 / 1277 : ℝ) * a + (6250 / 1277 : ℝ) * b + (6250 / 1277 : ℝ) * m + (-6250 / 1277 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (-38300 / 11493 : ℝ) * a + (-38300 / 11493 : ℝ) * b + (-2125 / 3831 : ℝ) * m + (38300 / 11493 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (3260 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (-4807 / 6385 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-47290 / 11493 : ℝ) * a + (10175 / 11493 : ℝ) * b + (-7250 / 3831 : ℝ) * m + (190478 / 57465 : ℝ) := by first | assumption | linarith
            exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs118 : 0 ≤ (410710 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (-1421147 / 351335 : ℝ)
            ·
              have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (410710 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (-1421147 / 351335 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-547130 / 70267 : ℝ) * a + (515250 / 70267 : ℝ) * b + (506875 / 70267 : ℝ) * m + (838441 / 351335 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (255170 / 70267 : ℝ) * a + (-671500 / 70267 : ℝ) * b + (-447500 / 70267 : ℝ) * m + (340291 / 351335 : ℝ) := by first | assumption | linarith
              exact tetra12 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs120 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ)
              ·
                have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (-291960 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (1178732 / 351335 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (547130 / 210801 : ℝ) * a + (-171750 / 70267 : ℝ) * b + (-506875 / 210801 : ℝ) * m + (-838441 / 1054005 : ℝ) := by first | assumption | linarith
                exact tetra13 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs122 : 0 ≤ (20040 / 13783 : ℝ) * a + (-48875 / 13783 : ℝ) * b + (-36250 / 13783 : ℝ) * m + (23847 / 68915 : ℝ)
                ·
                  have hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (766000 / 179179 : ℝ) * a + (766000 / 179179 : ℝ) * b + (127500 / 179179 : ℝ) * m + (-766000 / 179179 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (20040 / 13783 : ℝ) * a + (-48875 / 13783 : ℝ) * b + (-36250 / 13783 : ℝ) * m + (23847 / 68915 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-69570 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (282694 / 81445 : ℝ) := by first | assumption | linarith
                  exact tetra14 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ) := by first | assumption | linarith
                  have hq1 : 0 ≤ (93320 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (-319999 / 81445 : ℝ) := by first | assumption | linarith
                  have hq2 : 0 ≤ (190950 / 16289 : ℝ) * a + (-623500 / 16289 : ℝ) * b + (-502500 / 16289 : ℝ) * m + (118541 / 16289 : ℝ) := by first | assumption | linarith
                  have hq3 : 0 ≤ (-20040 / 1253 : ℝ) * a + (48875 / 1253 : ℝ) * b + (36250 / 1253 : ℝ) * m + (-23847 / 6265 : ℝ) := by first | assumption | linarith
                  exact tetra15 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs125 : 0 ≤ (-38300 / 11493 : ℝ) * a + (-38300 / 11493 : ℝ) * b + (-2125 / 3831 : ℝ) * m + (38300 / 11493 : ℝ)
        ·
          have hq0 : 0 ≤ (6250 / 1277 : ℝ) * a + (6250 / 1277 : ℝ) * b + (6250 / 1277 : ℝ) * m + (-6250 / 1277 : ℝ) := by first | assumption | linarith
          have hq1 : 0 ≤ (-38300 / 11493 : ℝ) * a + (-38300 / 11493 : ℝ) * b + (-2125 / 3831 : ℝ) * m + (38300 / 11493 : ℝ) := by first | assumption | linarith
          have hq2 : 0 ≤ (3260 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (-4807 / 6385 : ℝ) := by first | assumption | linarith
          have hq3 : 0 ≤ (-47290 / 11493 : ℝ) * a + (10175 / 11493 : ℝ) * b + (-7250 / 3831 : ℝ) * m + (190478 / 57465 : ℝ) := by first | assumption | linarith
          exact tetra11 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs127 : 0 ≤ (410710 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (-1421147 / 351335 : ℝ)
          ·
            have hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ) := by first | assumption | linarith
            have hq1 : 0 ≤ (766000 / 179179 : ℝ) * a + (766000 / 179179 : ℝ) * b + (127500 / 179179 : ℝ) * m + (-766000 / 179179 : ℝ) := by first | assumption | linarith
            have hq2 : 0 ≤ (20040 / 13783 : ℝ) * a + (-48875 / 13783 : ℝ) * b + (-36250 / 13783 : ℝ) * m + (23847 / 68915 : ℝ) := by first | assumption | linarith
            have hq3 : 0 ≤ (-69570 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (282694 / 81445 : ℝ) := by first | assumption | linarith
            exact tetra14 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs129 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ)
            ·
              have hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ) := by first | assumption | linarith
              have hq1 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ) := by first | assumption | linarith
              have hq2 : 0 ≤ (-291960 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (1178732 / 351335 : ℝ) := by first | assumption | linarith
              have hq3 : 0 ≤ (547130 / 210801 : ℝ) * a + (-171750 / 70267 : ℝ) * b + (-506875 / 210801 : ℝ) * m + (-838441 / 1054005 : ℝ) := by first | assumption | linarith
              exact tetra13 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs131 : 0 ≤ (20040 / 13783 : ℝ) * a + (-48875 / 13783 : ℝ) * b + (-36250 / 13783 : ℝ) * m + (23847 / 68915 : ℝ)
              ·
                have hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (766000 / 179179 : ℝ) * a + (766000 / 179179 : ℝ) * b + (127500 / 179179 : ℝ) * m + (-766000 / 179179 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (20040 / 13783 : ℝ) * a + (-48875 / 13783 : ℝ) * b + (-36250 / 13783 : ℝ) * m + (23847 / 68915 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-69570 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (282694 / 81445 : ℝ) := by first | assumption | linarith
                exact tetra14 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ) := by first | assumption | linarith
                have hq1 : 0 ≤ (93320 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (-319999 / 81445 : ℝ) := by first | assumption | linarith
                have hq2 : 0 ≤ (190950 / 16289 : ℝ) * a + (-623500 / 16289 : ℝ) * b + (-502500 / 16289 : ℝ) * m + (118541 / 16289 : ℝ) := by first | assumption | linarith
                have hq3 : 0 ≤ (-20040 / 1253 : ℝ) * a + (48875 / 1253 : ℝ) * b + (36250 / 1253 : ℝ) * m + (-23847 / 6265 : ℝ) := by first | assumption | linarith
                exact tetra15 a b m hq0 hq1 hq2 hq3
  ·
    have hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ) := by first | assumption | linarith
    have hq1 : 0 ≤ (766000 / 179179 : ℝ) * a + (766000 / 179179 : ℝ) * b + (127500 / 179179 : ℝ) * m + (-766000 / 179179 : ℝ) := by first | assumption | linarith
    have hq2 : 0 ≤ (20040 / 13783 : ℝ) * a + (-48875 / 13783 : ℝ) * b + (-36250 / 13783 : ℝ) * m + (23847 / 68915 : ℝ) := by first | assumption | linarith
    have hq3 : 0 ≤ (-69570 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (282694 / 81445 : ℝ) := by first | assumption | linarith
    exact tetra14 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ))
    (hs2 : ¬ (0 ≤ (81968 / 4275 : ℝ) * a + (-500 / 171 : ℝ) * b + (100 / 9 : ℝ) * m + (-1738988 / 106875 : ℝ)))
    (hs48 : ¬ (0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ)))
    (hs74 : ¬ (0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ)))
    (hs76 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ))
    (hs77 : ¬ (0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ)))
    (hs79 : 0 ≤ (1902 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-42442 / 10625 : ℝ))
    (hs80 : ¬ (0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ)))
    (hs82 : ¬ (0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ)))
    (hs84 : ¬ (0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ)))
    (hs86 : ¬ (0 ≤ (-950 / 941 : ℝ) * a + (623500 / 189141 : ℝ) * b + (2500 / 941 : ℝ) * m + (-118541 / 189141 : ℝ)))
    (hs88 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ))
    (hs2 : ¬ (0 ≤ (81968 / 4275 : ℝ) * a + (-500 / 171 : ℝ) * b + (100 / 9 : ℝ) * m + (-1738988 / 106875 : ℝ)))
    (hs48 : ¬ (0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ)))
    (hs74 : ¬ (0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ)))
    (hs76 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ))
    (hs77 : ¬ (0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ)))
    (hs79 : 0 ≤ (1902 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-42442 / 10625 : ℝ))
    (hs80 : ¬ (0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ)))
    (hs82 : ¬ (0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ)))
    (hs84 : ¬ (0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ)))
    (hs86 : ¬ (0 ≤ (-950 / 941 : ℝ) * a + (623500 / 189141 : ℝ) * b + (2500 / 941 : ℝ) * m + (-118541 / 189141 : ℝ)))
    (hs88 : ¬ (0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ))),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1
