-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_occupied_grid_binomial_all_activity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:52:26.608482+00:00
-- url     : https://prove2.me/submissions/e2f18c42-8cb1-4c6c-b54a-fbf705ae10ed

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_8d.hex_51.Thm_AvramDividend_Classical_avram_a26_probability_void_complement_is_unitInterval_parameter_20261116
import Theorems.hex_81.hex_46.Thm_AvramDividend_Classical_avram_p2_e_compensator_intrinsic_rectangle_count_measurable
import Theorems.hex_2a.hex_62.Thm_AvramDividend_Classical_avram_a27_same_source_ENNReal_occupied_Bernoulli_parameter_corrected_20261116
import Theorems.hex_a6.hex_e6.Thm_AvramDividend_Classical_avram_a27_original_occupied_Borel_grid_indicator_zero_one_and_card_sum_20261116
import Theorems.hex_c2.hex_82.Thm_AvramDividend_Classical_avram_a27_binomial_law_transport_from_original_iid_sum_20261116
import Theorems.hex_6b.hex_09.Thm_AvramDividend_Classical_avram_a27_original_negative_Borel_physical_equal_grid_cell_counts_jointly_independent_20261116
import Theorems.hex_43.hex_9d.Thm_AvramDividend_Classical_avram_a27_original_shifted_Borel_physical_occupancy_event_stationary_20261116
open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section
private theorem a07_occupied_iid_all_activity
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ))
    (n : ℕ) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let δ : ℝ≥0 := T / (n : ℝ≥0)
    let Y : Fin n → Ω → ℕ := fun i ω =>
      if NX ω (Ioc ((i.val : ℝ≥0) * δ)
        (((i.val + 1 : ℕ) : ℝ≥0) * δ) ×ˢ B) = 0
      then 0 else 1
    (∀ i, Measurable (Y i)) ∧
      iIndepFun Y P ∧
      ∀ i : Fin n, P {ω : Ω | Y i ω = 1} =
        P {ω : Ω | NX ω (Ioc 0 δ ×ˢ B) ≠ 0} := by
  classical
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let δ : ℝ≥0 := T / (n : ℝ≥0)
  let C : Fin n → Ω → ℝ≥0∞ := fun i ω =>
    NX ω (Ioc ((i.val : ℝ≥0) * δ)
      (((i.val + 1 : ℕ) : ℝ≥0) * δ) ×ˢ B)
  let Y : Fin n → Ω → ℕ := fun i ω => if C i ω = 0 then 0 else 1
  change (∀ i, Measurable (Y i)) ∧
    iIndepFun Y P ∧
    ∀ i, P {ω : Ω | Y i ω = 1} =
      P {ω : Ω | NX ω (Ioc 0 δ ×ˢ B) ≠ 0}
  let g : ℝ≥0∞ → ℕ := fun z => if z = 0 then 0 else 1
  have hg : Measurable g := by
    exact measurable_const.ite (measurableSet_singleton (0 : ℝ≥0∞)) measurable_const
  have hCMeas (i : Fin n) : Measurable (C i) := by
    have hle : (i.val : ℝ≥0) * δ ≤
        (((i.val + 1 : ℕ) : ℝ≥0) * δ) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i.val) bot_le
    simpa only [C, NX] using
      (avram_p2_e_compensator_intrinsic_rectangle_count_measurable
        X ((i.val : ℝ≥0) * δ)
        (((i.val + 1 : ℕ) : ℝ≥0) * δ) hle B hB)
  have hCInd : iIndepFun C P := by
    simpa only [C, NX, δ] using
      (avram_a27_original_negative_Borel_physical_equal_grid_cell_counts_jointly_independent_20261116
        X T B hB n)
  have hInd : iIndepFun Y P := by
    have hh := hCInd.comp (fun _ => g) (fun _ => hg)
    simpa only [Y, C, g, Function.comp_def] using hh
  refine ⟨?_, hInd, ?_⟩
  · intro i
    have hh := hg.comp (hCMeas i)
    simpa only [Y, C, g, Function.comp_def] using hh
  · intro i
    have hq : ((i.val + 1 : ℕ) : ℝ≥0) * δ =
        (i.val : ℝ≥0) * δ + δ := by
      simp [Nat.cast_add, add_mul]
    have hLaw :=
      avram_a27_original_shifted_Borel_physical_occupancy_event_stationary_20261116
        X ((i.val : ℝ≥0) * δ) δ B hB
    have hEvent : {ω : Ω | Y i ω = 1} =
        {ω : Ω | C i ω ≠ 0} := by
      ext ω
      simp [Y, g]
    rw [hEvent]
    simpa only [C, NX, hq] using hLaw

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
    let Z : ℕ → Ω → ℕ := fun n ω =>
      ((Finset.range n).filter (fun i : ℕ =>
        NX ω (Ioc ((i : ℝ≥0) * δ n)
          (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
    ∃ p : ℕ → unitInterval,
      (∀ n : ℕ, (p n : ℝ) =
        1 - (P {ω : Ω | NX ω (Ioc 0 (δ n) ×ˢ B) = 0}).toReal) ∧
      ∀ n : ℕ, P.map (Z n) = Bin(n, p n) := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
  let Z : ℕ → Ω → ℕ := fun n ω =>
    ((Finset.range n).filter (fun i : ℕ =>
      NX ω (Ioc ((i : ℝ≥0) * δ n)
        (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
  let E : ℕ → Set Ω := fun n => {ω : Ω |
    NX ω (Ioc 0 (δ n) ×ˢ B) = 0}
  obtain ⟨p, hp⟩ :=
    avram_a26_probability_void_complement_is_unitInterval_parameter_20261116 P E
  refine ⟨p, ?_, ?_⟩
  · intro n
    simpa only [E, NX, δ] using hp n
  · intro n
    let Y : Fin n → Ω → ℕ := fun i ω =>
      if NX ω (Ioc ((i.val : ℝ≥0) * δ n)
        (((i.val + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) = 0
      then 0 else 1
    obtain ⟨hMeas, hIndep, hSame⟩ :=
      a07_occupied_iid_all_activity
        X T B hB hNeg n
    have hMeas' : ∀ i : Fin n, Measurable (Y i) := by
      simpa only [NX, δ, Y] using hMeas
    have hIndep' : iIndepFun Y P := by
      simpa only [NX, δ, Y] using hIndep
    have hBoth :=
      avram_a27_original_occupied_Borel_grid_indicator_zero_one_and_card_sum_20261116
        X T B n
    have h01 : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1 := by
      simpa only [NX, δ, Y] using hBoth.1
    let C : Ω → ℝ≥0∞ := fun ω => NX ω (Ioc 0 (δ n) ×ˢ B)
    have hC : Measurable C := by
      simpa only [C, NX] using
        (avram_p2_e_compensator_intrinsic_rectangle_count_measurable
          X 0 (δ n) bot_le B hB)
    have hSame' : ∀ i : Fin n,
        P {ω : Ω | Y i ω = 1} = P {ω : Ω | C ω ≠ 0} := by
      simpa only [Y, C, NX, δ] using hSame
    have hp' : (p n : ℝ) = 1 - (P {ω : Ω | C ω = 0}).toReal := by
      simpa only [E, C] using hp n
    have hP :=
      avram_a27_same_source_ENNReal_occupied_Bernoulli_parameter_corrected_20261116
        P n Y C hC hSame' (p n) hp'
    have hZ : ∀ ω : Ω, Z n ω = ∑ i : Fin n, Y i ω := by
      simpa only [NX, δ, Z, Y] using hBoth.2
    exact avram_a27_binomial_law_transport_from_original_iid_sum_20261116
      P n Y hMeas' h01 hIndep' (p n) hP (Z n) hZ
