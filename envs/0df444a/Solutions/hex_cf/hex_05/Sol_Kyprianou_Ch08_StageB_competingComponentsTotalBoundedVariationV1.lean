-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.competingComponentsTotalBoundedVariationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:46:48.454898+00:00
-- url     : https://prove2.me/submissions/f1cc16ff-ea5e-4149-a4d3-e3ab849b0a10

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_6e.hex_0c.Thm_Kyprianou_Ch08_StageB_negativeLevyBoundedVariationMomentEquivV1
import Theorems.hex_22.hex_47.Thm_Kyprianou_Ch08_StageB_locallyBoundedVariation_finsetSumV1
import Theorems.hex_a5.hex_7c.Thm_Kyprianou_Ch02_levyBoundedVariationSufficiencyV1
import Theorems.hex_b9.hex_cb.Thm_Kyprianou_Ch02_levyBoundedVariationNecessityV1
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

private theorem repackTripletWithVarianceV1
    (T : ProbabilityTheory.LevyKhintchineTriple) (σ : ℝ≥0) (hσ : σ^2 = T.gaussianVariance) :
    (⟨-(-T.drift),σ^2,T.levyMeasure,T.levyMeasure_isLevyMeasure⟩ : ProbabilityTheory.LevyKhintchineTriple) = T := by
  cases T
  simp only at hσ
  simp [hσ]

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (n : ℕ) (C : CompetingRiskPathData Ω n)
    (T : Fin n → ProbabilityTheory.LevyKhintchineTriple)
    (hC : HasIndependentCompetingLevyComponents P n C D T)
    (hBV : ∀ i, HasBoundedVariationTriplet ((T i).gaussianVariance : ℝ) (T i).levyMeasure) :
    HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure := by
  have hpaths (i : Fin n) :
      ∀ᵐ w ∂P, LocallyBoundedVariationOn (fun t : ℝ≥0 => C.component i t w) univ := by
    obtain ⟨hX,hneg,hChar⟩ := hC.2.1 i
    have hv : (0 : ℝ≥0)^2 = (T i).gaussianVariance := by
      apply NNReal.coe_injective
      simpa only [NNReal.coe_pow, NNReal.coe_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        using (hBV i).1.symm
    exact Kyprianou.Ch02.levyBoundedVariationSufficiencyV1 (-(T i).drift) 0
      (T i).levyMeasure (T i).levyMeasure_isLevyMeasure P (C.component i) hX
      (by simpa only [repackTripletWithVarianceV1 (T i) 0 hv] using hChar)
      ⟨rfl, (negativeLevyBoundedVariationMomentEquivV1 _ (T i).levyMeasure_isLevyMeasure hneg).mp (hBV i).2⟩
  have hTotal : ∀ᵐ w ∂P, LocallyBoundedVariationOn (fun t : ℝ≥0 => D.X t w) univ := by
    filter_upwards [ae_all_iff.mpr hpaths] with w hw
    have he : (fun t : ℝ≥0 => D.X t w) = fun t => ∑ i : Fin n, C.component i t w := by
      funext t
      rw [← hC.1, C.pathSum]
    rw [he]
    exact locallyBoundedVariation_finsetSumV1 Finset.univ _ univ (fun i _ => hw i)
  let σ := Real.toNNReal D.gaussianCoefficient
  have hSig : ((σ : ℝ≥0) : ℝ) = D.gaussianCoefficient :=
    Real.coe_toNNReal _ D.gaussianNonnegative
  have hv : σ^2 = D.triplet.gaussianVariance := by
    apply NNReal.coe_injective
    simpa only [NNReal.coe_pow,hSig] using D.gaussianVarianceMatch
  obtain ⟨hz,hI⟩ := Kyprianou.Ch02.levyBoundedVariationNecessityV1
    (-D.triplet.drift) σ D.triplet.levyMeasure D.triplet.levyMeasure_isLevyMeasure
    P D.X D.levy (by simpa only [repackTripletWithVarianceV1 D.triplet σ hv] using D.characteristic) hTotal
  exact ⟨hSig.symm.trans (by rw [hz,NNReal.coe_zero]),
    (negativeLevyBoundedVariationMomentEquivV1 _ D.triplet.levyMeasure_isLevyMeasure D.negativeJumps).mpr hI⟩
