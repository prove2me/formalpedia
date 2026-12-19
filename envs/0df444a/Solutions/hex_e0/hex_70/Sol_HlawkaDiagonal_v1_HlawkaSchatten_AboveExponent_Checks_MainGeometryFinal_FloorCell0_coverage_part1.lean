-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0.coverage_part1
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:39:02.523229+00:00
-- url     : https://prove2.me/submissions/69592b82-f385-48a1-978b-dcf81b3814bd

import Definitions.hex_7f.hex_11.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_FloorCell0Final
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
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0

set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ))
    (hq1 : 0 ≤ (9 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (-144 / 25 : ℝ))
    (hq2 : 0 ≤ (-3571 / 530 : ℝ) * a + (-50 / 13 : ℝ) * b + (115 / 13 : ℝ) * m + (45211 / 13250 : ℝ))
    (hq3 : 0 ≤ (4801 / 530 : ℝ) * a + (-5 : ℝ) * m + (-51641 / 13250 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (4051 / 530 : ℝ) * a + (-5 : ℝ) * m + (-39641 / 13250 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-4321 / 530 : ℝ) * a + (-50 / 13 : ℝ) * b + (115 / 13 : ℝ) * m + (57211 / 13250 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (402 / 53 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (-6432 / 1325 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ))
    (hq1 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ))
    (hq2 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ))
    (hq3 : 0 ≤ (-679825 / 126882 : ℝ) * a + (625 / 126 : ℝ) * b + (-625 / 171 : ℝ) * m + (208513 / 126882 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (2675 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-864 / 371 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-859375 / 126882 : ℝ) * a + (625 / 126 : ℝ) * b + (-625 / 171 : ℝ) * m + (323425 / 126882 : ℝ), (120325 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-67945 / 18126 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-30000 / 4801 : ℝ) * m + (11400 / 4801 : ℝ))
    (hq1 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ))
    (hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ))
    (hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-3750 / 4801 : ℝ) * m + (1425 / 4801 : ℝ), (-50 / 13 : ℝ) * a + (83750 / 62413 : ℝ) * m + (121807 / 62413 : ℝ), (-3750 / 4801 : ℝ) * m + (1425 / 4801 : ℝ), (-3750 / 4801 : ℝ) * m + (1425 / 4801 : ℝ), (-3750 / 4801 : ℝ) * m + (1425 / 4801 : ℝ), (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (138750 / 62413 : ℝ) * m + (-52725 / 62413 : ℝ), (-3750 / 4801 : ℝ) * m + (1425 / 4801 : ℝ), (50 / 13 : ℝ) * b + (21250 / 62413 : ℝ) * m + (-7638 / 4801 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ))
    (hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ))
    (hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-4626 / 175 : ℝ) * a + (4626 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ), (4689 / 175 : ℝ) * a + (-69707 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (-134 / 25 : ℝ) * a + (2992 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ))
    (hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ))
    (hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-22456 / 6875 : ℝ) * a + (-1294 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (-38057 / 20625 : ℝ) * a + (46807 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (92 / 825 : ℝ) * a + (2408 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0
set_option maxHeartbeats 0 in
theorem _root_.solution (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : 0 ≤ (9 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (-144 / 25 : ℝ))
    (hs2 : 0 ≤ (-3571 / 530 : ℝ) * a + (-50 / 13 : ℝ) * b + (115 / 13 : ℝ) * m + (45211 / 13250 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs3 : 0 ≤ (4801 / 530 : ℝ) * a + (-5 : ℝ) * m + (-51641 / 13250 : ℝ)
  ·
    have hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ) := by linarith
    have hq1 : 0 ≤ (9 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (-144 / 25 : ℝ) := by linarith
    have hq2 : 0 ≤ (-3571 / 530 : ℝ) * a + (-50 / 13 : ℝ) * b + (115 / 13 : ℝ) * m + (45211 / 13250 : ℝ) := by linarith
    have hq3 : 0 ≤ (4801 / 530 : ℝ) * a + (-5 : ℝ) * m + (-51641 / 13250 : ℝ) := by linarith
    exact tetra0 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs5 : 0 ≤ (54386 / 15741 : ℝ) * a + (-950 / 297 : ℝ) * b + (700 / 297 : ℝ) * m + (-417026 / 393525 : ℝ)
    ·
      have hq0 : 0 ≤ (-30000 / 4801 : ℝ) * m + (11400 / 4801 : ℝ) := by linarith
      have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ) := by linarith
      have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ) := by linarith
      have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ) := by linarith
      exact tetra3 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs7 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ)
      ·
        by_cases hs8 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ)
        ·
          have hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ) := by linarith
          have hq1 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ) := by linarith
          have hq2 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ) := by linarith
          have hq3 : 0 ≤ (-679825 / 126882 : ℝ) * a + (625 / 126 : ℝ) * b + (-625 / 171 : ℝ) * m + (208513 / 126882 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs10 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ)
          ·
            have hq0 : 0 ≤ (-30000 / 4801 : ℝ) * m + (11400 / 4801 : ℝ) := by linarith
            have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ) := by linarith
            have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ) := by linarith
            have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs12 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ)
            ·
              have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ) := by linarith
              have hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
              have hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
              have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
              have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
        have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
        have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
        have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
        exact tetra5 a b m hq0 hq1 hq2 hq3
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0
