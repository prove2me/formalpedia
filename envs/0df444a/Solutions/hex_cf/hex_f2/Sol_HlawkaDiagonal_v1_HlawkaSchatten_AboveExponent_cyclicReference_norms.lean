-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.cyclicReference_norms
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:24:01.330201+00:00
-- url     : https://prove2.me/submissions/ca41e3ae-7e20-40b2-8ff4-067384135fcc

import Definitions.hex_89.hex_6e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_ReferenceData
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_b1.hex_33.Def_HlawkaSchatten_DiagonalConstruction_CyclicWitness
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
import Theorems.hex_12.hex_e5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reference_pair_shape
import Theorems.hex_97.hex_57.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclicA_pos
import Theorems.hex_35.hex_23.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_const
import Theorems.hex_96.hex_e1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicX
import Theorems.hex_81.hex_5d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicXY
import Theorems.hex_bd.hex_35.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicXZ
import Theorems.hex_bf.hex_53.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicY
import Theorems.hex_2d.hex_99.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicYZ
import Theorems.hex_a0.hex_e6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicZ
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
private theorem reference_row_0 (p tau : ℝ) :
    cyclicReference p tau 0 = cyclicReferenceScale p tau • _root_.HlawkaSchatten.DiagonalConstruction.cyclicX tau := by
  ext m
  fin_cases m <;> simp [cyclicReference, _root_.HlawkaSchatten.DiagonalConstruction.cyclicX, Pi.smul_apply, smul_eq_mul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
private theorem reference_row_1 (p tau : ℝ) :
    cyclicReference p tau 1 = cyclicReferenceScale p tau • _root_.HlawkaSchatten.DiagonalConstruction.cyclicY tau := by
  ext m
  fin_cases m <;> simp [cyclicReference, _root_.HlawkaSchatten.DiagonalConstruction.cyclicY, Pi.smul_apply, smul_eq_mul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
private theorem reference_row_2 (p tau : ℝ) :
    cyclicReference p tau 2 = cyclicReferenceScale p tau • _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ tau := by
  ext m
  fin_cases m <;> simp [cyclicReference, _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ, Pi.smul_apply, smul_eq_mul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
private theorem reference_pair_0 (p tau : ℝ) :
    stationarityPair (cyclicReference p tau) 0 =
      cyclicReferenceScale p tau • (_root_.HlawkaSchatten.DiagonalConstruction.cyclicY tau + _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ tau) := by
  ext m
  fin_cases m <;> simp [reference_pair_shape, _root_.HlawkaSchatten.DiagonalConstruction.cyclicY, _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ, Pi.smul_apply, smul_eq_mul] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
private theorem reference_pair_1 (p tau : ℝ) :
    stationarityPair (cyclicReference p tau) 1 =
      cyclicReferenceScale p tau • (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX tau + _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ tau) := by
  ext m
  fin_cases m <;> simp [reference_pair_shape, _root_.HlawkaSchatten.DiagonalConstruction.cyclicX, _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ, Pi.smul_apply, smul_eq_mul] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
private theorem reference_pair_2 (p tau : ℝ) :
    stationarityPair (cyclicReference p tau) 2 =
      cyclicReferenceScale p tau • (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX tau + _root_.HlawkaSchatten.DiagonalConstruction.cyclicY tau) := by
  ext m
  fin_cases m <;> simp [reference_pair_shape, _root_.HlawkaSchatten.DiagonalConstruction.cyclicX, _root_.HlawkaSchatten.DiagonalConstruction.cyclicY, Pi.smul_apply, smul_eq_mul] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
private theorem reference_total {p tau : ℝ} (ht : 0 < 2 - tau) :
    stationarityTotal (cyclicReference p tau) =
      (fun _ : Fin 3 => 1 / (3 : ℝ) ^ (1 / p)) := by
  have hr : 0 < (3 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  ext m
  fin_cases m <;> simp [stationarityTotal, cyclicReference, Fin.sum_univ_three]
  all_goals unfold cyclicReferenceScale
  all_goals field_simp [hr.ne', ht.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
theorem _root_.solution {p tau : ℝ} (hp : 2 < p)
    (ht : tau ∈ Ioo (1 / 2 : ℝ) 1) :
    0 < cyclicReferenceScale p tau ∧
      0 < cyclicReferenceInputLength p tau ∧
      0 < cyclicReferencePairLength p tau ∧
      stationarityTotal (cyclicReference p tau) = (fun _ : Fin 3 => 1 / (3 : ℝ) ^ (1 / p)) ∧
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal (cyclicReference p tau)) = 1 ∧
      (∀ i : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (cyclicReference p tau i) = cyclicReferenceInputLength p tau) ∧
      (∀ i : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair (cyclicReference p tau) i) =
        cyclicReferencePairLength p tau) := by
  have hp0 : 0 < p := by linarith
  have ht0 : 0 ≤ tau := by linarith [ht.1]
  have htwo : 0 < 2 - tau := by linarith [ht.2]
  have hr : 0 < (3 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < cyclicReferenceScale p tau := one_div_pos.mpr (mul_pos hr htwo)
  have ha : 0 < _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p tau := cyclicA_pos ht0
  have hb : 0 < _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p tau := by unfold _root_.HlawkaSchatten.DiagonalConstruction.cyclicB; positivity
  have htotal := reference_total (p := p) htwo
  have htotalNorm : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal (cyclicReference p tau)) = 1 := by
    rw [htotal, lpNorm_const hp0]
    simp only [Fintype.card_fin, Real.norm_eq_abs]
    rw [abs_of_pos (one_div_pos.mpr hr)]
    field_simp
    norm_num
  have hInput : ∀ i : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (cyclicReference p tau i) =
      cyclicReferenceInputLength p tau := by
    intro i
    fin_cases i
    · change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (cyclicReference p tau 0) = _
      rw [reference_row_0, lpNorm_smul hp0, abs_of_pos hc, lpNorm_cyclicX ht0]
      exact mul_comm _ _
    · change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (cyclicReference p tau 1) = _
      rw [reference_row_1, lpNorm_smul hp0, abs_of_pos hc, lpNorm_cyclicY ht0]
      exact mul_comm _ _
    · change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (cyclicReference p tau 2) = _
      rw [reference_row_2, lpNorm_smul hp0, abs_of_pos hc, lpNorm_cyclicZ ht0]
      exact mul_comm _ _
  have hPair : ∀ i : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair (cyclicReference p tau) i) =
      cyclicReferencePairLength p tau := by
    intro i
    fin_cases i
    · change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair (cyclicReference p tau) 0) = _
      rw [reference_pair_0, lpNorm_smul hp0, abs_of_pos hc, lpNorm_cyclicYZ]
      exact mul_comm _ _
    · change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair (cyclicReference p tau) 1) = _
      rw [reference_pair_1, lpNorm_smul hp0, abs_of_pos hc, lpNorm_cyclicXZ]
      exact mul_comm _ _
    · change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair (cyclicReference p tau) 2) = _
      rw [reference_pair_2, lpNorm_smul hp0, abs_of_pos hc, lpNorm_cyclicXY]
      exact mul_comm _ _
  exact ⟨hc, mul_pos ha hc, mul_pos hb hc, htotal, htotalNorm, hInput, hPair⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
