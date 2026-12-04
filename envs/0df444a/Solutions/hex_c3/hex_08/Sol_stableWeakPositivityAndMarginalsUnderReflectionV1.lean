-- Prove2me | solution 1 for stableWeakPositivityAndMarginalsUnderReflectionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:06:55.237501+00:00
-- url     : https://prove2.me/submissions/acd9163a-d37f-4ed0-9595-17790fd088b2

import Theorems.hex_6a.hex_39.Thm_rogozinConstantPositivityPrecludesCompoundPoissonV1
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (α ρ : ℝ) (hX : IsRealLevyProcess P X)
    (hRho : 0 < ρ ∧ ρ < 1)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/α))*X 1 w ∈ B})
    (hPos : ∀ t : NNReal, 0 < t → P {w | 0 ≤ X t w} = ENNReal.ofReal ρ) :
    (∀ t : NNReal, 0 < t → P {w | 0 < X t w} = ENNReal.ofReal ρ) ∧
    (∀ t : NNReal, 0 < t → P {w | 0 ≤ -X t w} = ENNReal.ofReal (1-ρ)) ∧
    (∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | -X t w ∈ B} = P {w | ((t:ℝ)^(1/α))*(-X 1 w) ∈ B}) := by
  let U : Set ℝ := Ioi 0
  have hVol : 0 < volume U :=
    isOpen_Ioi.measure_pos volume ⟨1, by simp [U]⟩
  have hNe : volume.restrict U ≠ 0 := by
    intro h
    have h' : volume.restrict U univ = 0 := by simp [h]
    rw [Measure.restrict_apply_univ] at h'
    exact hVol.ne' h'
  letI : NeZero (volume.restrict U) := ⟨hNe⟩
  have hNC := rogozinConstantPositivityPrecludesCompoundPoissonV1 P X ρ hRho hPos
  have hZero := Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 P X hX hNC 0
  have hA : ∀ᵐ t ∂volume.restrict U, t ∈ U ∧ P {w | X t.toNNReal w = 0} = 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet U),hZero]
      with t ht hz
    exact ⟨ht,hz⟩
  obtain ⟨s,hs,hz⟩ := hA.exists
  have hAtomConst (t : NNReal) (ht : 0 < t) :
      P {w | X t w = 0} = P {w | X 1 w = 0} := by
    have hr : (0:ℝ) < (t:ℝ) := by exact_mod_cast ht
    have hpow := Real.rpow_pos_of_pos hr (1/α)
    have h := hStable t ht {0} (measurableSet_singleton 0)
    simpa only [Set.mem_singleton_iff,mul_eq_zero,hpow.ne',false_or] using h
  have hAtom (t : NNReal) (ht : 0 < t) : P {w | X t w = 0} = 0 := by
    rw [hAtomConst t ht, ← hAtomConst s.toNNReal (Real.toNNReal_pos.mpr hs), hz]
  have hStrict (t : NNReal) (ht : 0 < t) : P {w | 0 < X t w} = ENNReal.ofReal ρ := by
    rw [← hPos t ht]
    exact measure_congr <| (ae_iff.mpr (by simpa using hAtom t ht) :
      ∀ᵐ w ∂P, X t w ≠ 0).mono (fun w hw =>
        propext (show (0 < X t w) ↔ (0 ≤ X t w) from
          ⟨le_of_lt,fun h => lt_of_le_of_ne h hw.symm⟩))
  refine ⟨hStrict, ?_, ?_⟩
  · intro t ht
    have hEq : {w | 0 ≤ -X t w} = {w | 0 < X t w}ᶜ := by ext w; simp
    rw [hEq, measure_compl (measurableSet_lt measurable_const (hX.1 t)) (measure_ne_top _ _),
      measure_univ,hStrict t ht,ENNReal.ofReal_sub 1 hRho.1.le,ENNReal.ofReal_one]
  · intro t ht B hB
    have h := hStable t ht ((fun r : ℝ => -r) ⁻¹' B) (measurable_neg hB)
    change P {w | -X t w ∈ B} = P {w | -(((t:ℝ)^(1/α))*X 1 w) ∈ B} at h
    simpa only [mul_neg] using h
