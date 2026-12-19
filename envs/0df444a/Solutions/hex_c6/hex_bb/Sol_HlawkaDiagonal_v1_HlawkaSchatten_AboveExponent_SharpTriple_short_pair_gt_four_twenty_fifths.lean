-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.short_pair_gt_four_twenty_fifths
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:22:46.790835+00:00
-- url     : https://prove2.me/submissions/c7a9e250-a1c6-423d-ba0e-390598dfa1d4

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_55.hex_13.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ActualShortCorner
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_35.hex_b5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Reduction_TrialUpperBounds_certificate_batch_001
import Theorems.hex_8e.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_actual_corner_negative_long
import Theorems.hex_26.hex_7b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_actual_corner_positive_long
import Theorems.hex_31.hex_98.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_actual_short_corner_bootstrap
import Theorems.hex_a2.hex_c8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_actual_short_corner_sharp_angular
import Theorems.hex_b3.hex_3d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_necessary_error_lower
import Theorems.hex_86.hex_ec.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_six_contradiction
import Theorems.hex_ba.hex_d4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_low_line
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The rational lower curve knot is strictly below the actual threshold. -/
private theorem criticalExponent_gt_65_24 : (65 / 24 : ℝ) < criticalExponent := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Reduction.TrialUpperBounds.certificate_batch_001)

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The original actual two-short-input corner is impossible, including all its closed boundaries. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (Y : SharpTriple p) (isLongT isT : Bool)
    (hw : ∀ i : Fin 3, 0 < stationarityTotal Y.inputs i)
    (hkind0 : if isLongT then Y.IsTColumn 0 0 else Y.IsDColumn 0 0)
    (hhead0 : isLongT = true → stationarityTotal Y.inputs 0 < Y.pairUnit 0 0)
    (hD1 : Y.IsDColumn 1 1)
    (hkind : if isT then Y.IsTColumn 2 2 else Y.IsDColumn 2 2)
    (hhead : isT = true → stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (hone : isLongT = true → isT = false) :
    (4 / 25 : ℝ) < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) := by
  by_contra hn
  have hR : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) ≤ (4 / 25 : ℝ) := le_of_not_gt hn
  let s := p - 1
  let a := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0)
  let R := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2)
  let Q := Y.shortCornerSize isT
  let E := Q ^ p
  let ell := sharpReciprocal p
  have hs : 1 < s := by dsimp only [s]; linarith only [two_lt_criticalExponent, hp]
  have hslo : (17 / 10 : ℝ) ≤ s := by dsimp only [s]; linarith only [criticalExponent_gt_65_24, hp]
  have hs2 : s ≤ 2 := by dsimp only [s]; linarith only [hp3]
  have hsp : s + 1 = p := by dsimp only [s]; ring
  have hRpos : 0 < R := add_pos (Y.input_pos 1) (Y.input_pos 2)
  have hell := sharpReciprocal_pos_and_lt_one hp
  obtain ⟨ha92, hQ, hQhalf, hlen, hang, hupper, hER⟩ :=
    Y.actual_short_corner_bootstrap hp hp3 isT (hw 1) (hw 2) hD1 hkind hhead hR
  have hE : E ∈ Set.Ico (0 : ℝ) (1 / 2) :=
    ⟨Real.rpow_nonneg hQ p, by change Q ^ p < _; linarith only [hER, hR]⟩
  have hnecessary : 1 + (1 - E / (1 - E)) ^ (s / p) *
      (1 + (ell / (2 - ell)) * (2 : ℝ) ^ (1 - s) * R ^ s) ≤ 1 + ell / (2 - ell) := by
    cases ht : isLongT
    · have hk0 : Y.IsDColumn 0 0 := by simpa only [ht, Bool.false_eq_true, ↓reduceIte] using hkind0
      exact Y.actual_corner_negative_long hp hp3 isT hw hk0 hD1 hkind hhead hR
    · have hk0 : Y.IsTColumn 0 0 := by simpa only [ht, ↓reduceIte] using hkind0
      have ht2 := hone ht
      have hk2 : Y.IsDColumn 2 2 := by simpa only [ht2, Bool.false_eq_true, ↓reduceIte] using hkind
      have he := Y.actual_corner_positive_long hp hp3 hw hk0 (hhead0 ht) hD1 hk2 hR
      simpa only [E, Q, ht2] using he
  have hlower := corner_necessary_error_lower hs hell hRpos.le hE
    (by simpa only [hsp] using hnecessary)
  have hsharp := (Y.actual_short_corner_sharp_angular hp hp3 isT
    (hw 1) (hw 2) hD1 hkind hhead hR).2
  have hangular : a * Q ^ (s - 1) ≤ (s * (2 : ℝ) ^ (1 - 1 / s)) * R := by
    convert! hsharp using 1 <;> congr 1 <;> dsimp only [s, Q, a, R] <;> ring
  have hline := sharpReciprocal_low_line hp hp3
  have hdelta : (57 / 200 : ℝ) * (s - 171 / 100) ≤ 1 - ell := by
    dsimp only [s, ell]
    nlinarith only [hline]
  apply corner_original_six_contradiction hslo hs2 ⟨hRpos, hR⟩ ha92.le hQ hell hdelta hangular
  simpa only [hsp] using hlower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
