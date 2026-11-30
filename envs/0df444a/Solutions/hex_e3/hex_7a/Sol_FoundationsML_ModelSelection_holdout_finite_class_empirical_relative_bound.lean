-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_finite_class_empirical_relative_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:04:17.157597+00:00
-- url     : https://prove2.me/submissions/0cd97c3c-f9f0-4cd7-93ab-bdafb64e8785

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_21.hex_62.Thm_FoundationsML_ModelSelection_holdout_error_empirical_relative_bound
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.MCKAux

lemma emp_eq_ind {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h =
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
  classical
  unfold EmpiricalError
  congr 1
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma emp_meas {X Y : Type*} [MeasurableSpace X] (c h : X → Y)
    (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) :
    Measurable (fun S : Fin m → X => EmpiricalError S c h) := by
  have : (fun S : Fin m → X => EmpiricalError S c h) =
      fun S => (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
    funext S; exact emp_eq_ind S c h
  rw [this]
  have hf : Measurable ({x | h x ≠ c x}.indicator (1 : X → ℝ)) := measurable_one.indicator hA
  exact (Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))).div_const _

end FoundationsML.ModelSelection.MCKAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.MCKAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ j : Fin K, GeneralizationError D c (g j) ≤ EmpiricalError S c (g j) +
          Real.sqrt (2 * EmpiricalError S c (g j) * Real.log (K / δ) / m) +
          2 * Real.log (K / δ) / m}).toReal := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have : {S : Fin m → X | ∀ j : Fin 0, GeneralizationError D c (g j) ≤ EmpiricalError S c (g j) +
          Real.sqrt (2 * EmpiricalError S c (g j) * Real.log ((0 : ℕ) / δ) / m) +
          2 * Real.log ((0 : ℕ) / δ) / m} = Set.univ := by
      ext S; simp
    rw [this, measure_univ, ENNReal.toReal_one]; linarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set δ' := δ / K with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 := by
    rw [hδ', div_le_one hKr]
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hlog : Real.log (1 / δ') = Real.log (K / δ) := by
    rw [hδ', one_div_div]
  set E : Fin K → Set (Fin m → X) := fun j => {S | GeneralizationError D c (g j) ≤
      EmpiricalError S c (g j) + Real.sqrt (2 * EmpiricalError S c (g j) * Real.log (K / δ) / m) +
      2 * Real.log (K / δ) / m} with hE
  have hEm : ∀ j, MeasurableSet (E j) := by
    intro j
    have hr := emp_meas c (g j) (hA j) m
    exact measurableSet_le measurable_const
      ((hr.add ((hr.const_mul 2 |>.mul_const _ |>.div_const _).sqrt)).add measurable_const)
  have hEj : ∀ j, μ (E j)ᶜ ≤ ENNReal.ofReal δ' := by
    intro j
    have h1 := holdout_error_empirical_relative_bound D c (g j) (hA j) m hm δ' hδ'0 hδ'1
    rw [hlog] at h1
    rw [prob_compl_eq_one_sub (hEm j),
      ENNReal.le_ofReal_iff_toReal_le (by simp) hδ'0.le,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith
  apply prob_ge_one_sub_of_compl_le μ _ δ hδ0.le
  have hcompl : {S : Fin m → X | ∀ j : Fin K, GeneralizationError D c (g j) ≤
      EmpiricalError S c (g j) + Real.sqrt (2 * EmpiricalError S c (g j) * Real.log (K / δ) / m) +
      2 * Real.log (K / δ) / m}ᶜ = ⋃ j ∈ (Finset.univ : Finset (Fin K)), (E j)ᶜ := by
    ext S; simp [hE]
  rw [hcompl]
  calc μ (⋃ j ∈ (Finset.univ : Finset (Fin K)), (E j)ᶜ)
      ≤ ∑ j ∈ (Finset.univ : Finset (Fin K)), μ (E j)ᶜ := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin K)), ENNReal.ofReal δ' :=
        Finset.sum_le_sum (fun j _ => hEj j)
    _ = ENNReal.ofReal δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hδ']; field_simp
