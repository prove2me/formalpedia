-- Prove2me | solution 1 for Noba2021.Bridges.boundedAtomDeficitImpliesBV
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:00:32.207841+00:00
-- url     : https://prove2.me/submissions/6012bfdf-c215-4665-bc0c-1bc56c1560e5

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a7.hex_f3.Thm_Noba2021_Bridges_realExponentBoundFromAtoms
import Theorems.hex_fd.hex_88.Thm_Noba2021_Bridges_temporalCharacteristicComponents
import Theorems.hex_49.hex_e5.Thm_Noba2021_Bridges_finiteMassFromBoundedCosine
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (B : ℝ≥0) (hB : ∀ t : ℝ≥0, P {ω | M.X t ω ≠ 0} ≤ (B:ℝ≥0∞)*(t:ℝ≥0∞)) :
    BV M := by
  have hh := Noba2021.Bridges.realExponentBoundFromAtoms M B hB
  obtain ⟨ψ,_,hc,_⟩ := Noba2021.Bridges.temporalCharacteristicComponents M
  have hnn (t : ℝ) : 0 ≤ ∫ z, (1-Real.cos (t*z)) ∂M.ν :=
    integral_nonneg (fun _ => sub_nonneg.mpr (Real.cos_le_one _))
  have hσ : M.σ2 = 0 := by
    by_contra hn
    have hp : (0:ℝ) < M.σ2 := by exact_mod_cast pos_of_ne_zero hn
    let r : ℝ := Real.sqrt ((4*(B:ℝ)+2)/(M.σ2:ℝ))
    have hr : r^2 = (4*(B:ℝ)+2)/(M.σ2:ℝ) :=
      Real.sq_sqrt (div_nonneg (by positivity) hp.le)
    have hσr : (M.σ2:ℝ)*r^2 = 4*(B:ℝ)+2 := by
      rw [hr,mul_div_cancel₀ _ hp.ne']
    linarith [hh r,hnn r]
  letI : SigmaFinite M.ν := Noba2021.Bridges.levyMeasureSigmaFinite M.ν ⟨M.triplet.1,M.triplet.2.1⟩
  have hv := Noba2021.Bridges.finiteMassFromBoundedCosine M.ν M.triplet.1 (2*(B:ℝ))
    (by positivity) (fun t => (hc t).1) (fun t => by simpa [hσ] using hh t)
  refine ⟨hσ,lt_of_le_of_lt ?_ (hv.trans_lt ENNReal.ofReal_lt_top)⟩
  calc
    _ ≤ ∫⁻ _ in {z : ℝ | |z| < 1}, (1:ℝ≥0∞) ∂M.ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_lt measurable_abs measurable_const)] with z hz
      exact (ENNReal.ofReal_le_ofReal (show |z| ≤ 1 from hz.le)).trans_eq ENNReal.ofReal_one
    _ ≤ _ := by
      rw [lintegral_const, Measure.restrict_apply_univ,one_mul]
      exact measure_mono (subset_univ _)
