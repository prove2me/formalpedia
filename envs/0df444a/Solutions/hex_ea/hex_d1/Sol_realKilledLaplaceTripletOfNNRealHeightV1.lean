-- Prove2me | solution 1 for realKilledLaplaceTripletOfNNRealHeightV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:56:43.809605+00:00
-- url     : https://prove2.me/submissions/f6a489f8-4cc1-4d7e-abe7-ecaffce1c383

import Theorems.hex_58.hex_a0.Thm_Kyprianou_Ch06_WorkerC_scalarSubordinatorLaplaceExponent
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : NNReal → Ω → NNReal)
    (hS : IsSubordinatorProcess P (fun t w => (S t w : ℝ)))
    (η : ℝ) (hη : 0 ≤ η) :
    ∃ (d : ℝ) (Pi : Measure ℝ) (Φ : ℝ → ℝ),
      IsKilledLaplaceTriplet η d Pi Φ ∧
      ∀ (t : NNReal) (q : ℝ), 0 ≤ q →
        (∫ w, Real.exp (-q * (S t w : ℝ)) ∂P) = Real.exp (-(t : ℝ) * (Φ q - η)) := by
  obtain ⟨d,ν,hν0,hνInt,hν⟩ := WorkerC.scalarSubordinatorLaplaceExponent P S hS
  let C : NNReal → ℝ := fun s => s
  have hm : Measurable C := NNReal.continuous_coe.measurable
  let Pi := ν.map C
  have hPi0 : Pi (Iic 0) = 0 := by
    rw [Measure.map_apply hm measurableSet_Iic]
    suffices C ⁻¹' Iic 0 = {0} by rwa [this]
    ext y
    change (y : ℝ) ≤ 0 ↔ y = 0
    exact ⟨fun h => Subtype.ext (le_antisymm h y.2),fun h => h.symm ▸ le_rfl⟩
  have hPi (f : ℝ → ENNReal) (hf : Measurable f) :
      (∫⁻ x in Ioi (0 : ℝ), f x ∂Pi) = ∫⁻ y, f (C y) ∂ν := by
    rw [← lintegral_indicator measurableSet_Ioi,lintegral_map (hf.indicator measurableSet_Ioi) hm]
    apply lintegral_congr_ae
    have hna : ∀ᵐ y ∂ν, y ≠ 0 := by
      apply ae_iff.mpr
      simpa using hν0
    filter_upwards [hna] with y hy
    have hp : (C y) ∈ Ioi 0 := by
      exact NNReal.coe_pos.mpr (pos_of_ne_zero hy)
    simp [hp]
  let Φ : ℝ → ℝ := fun q => η + (d : ℝ) * q +
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-q * x)) ∂Pi
  refine ⟨d,Pi,Φ,⟨hη,d.2,hPi0,?_,by intro q hq; rfl⟩,?_⟩
  · rw [hPi _ (by fun_prop)]
    exact hνInt
  · intro t q hq
    have hh := hν t q.toNNReal
    have he : (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-q * x)) ∂Pi) =
        (∫⁻ z : NNReal, ENNReal.ofReal (1 - Real.exp (-q * (z : ℝ))) ∂ν).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae]
      · rw [hPi _ (by fun_prop)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz.le))
      · exact (by fun_prop : Measurable (fun z : ℝ => 1 - Real.exp (-q * z))).aestronglyMeasurable
    rw [Real.coe_toNNReal _ hq] at hh
    rw [hh]
    congr 2
    dsimp [Φ]
    rw [he]
    ring

