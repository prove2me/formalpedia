-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_finite_class_kl_test_set_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:29:38.328964+00:00
-- url     : https://prove2.me/submissions/f57194da-a7ac-42f4-8a8c-4282ef459ab6

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_bf.hex_a2.Thm_FoundationsML_ModelSelection_holdout_error_kl_test_set_bound
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.MKKAux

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

lemma compl_le_of_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (hE : MeasurableSet E) (η : ℝ) (hη : 0 ≤ η) (h : 1 - η ≤ (μ E).toReal) :
    μ Eᶜ ≤ ENNReal.ofReal η := by
  rw [prob_compl_eq_one_sub hE, ENNReal.le_ofReal_iff_toReal_le (by simp) hη,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

end FoundationsML.ModelSelection.MKKAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.MKKAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (hR1 : ∀ j, GeneralizationError D c (g j) < 1) (m : ℕ) (hm : 0 < m)
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ j : Fin K, EmpiricalError S c (g j) ≤ GeneralizationError D c (g j) →
          EmpiricalError S c (g j) *
              Real.log (EmpiricalError S c (g j) / GeneralizationError D c (g j)) +
            (1 - EmpiricalError S c (g j)) *
              Real.log ((1 - EmpiricalError S c (g j)) / (1 - GeneralizationError D c (g j))) ≤
            Real.log (K / δ) / m}).toReal := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have : {S : Fin m → X | ∀ j : Fin 0, EmpiricalError S c (g j) ≤ GeneralizationError D c (g j) →
          EmpiricalError S c (g j) *
              Real.log (EmpiricalError S c (g j) / GeneralizationError D c (g j)) +
            (1 - EmpiricalError S c (g j)) *
              Real.log ((1 - EmpiricalError S c (g j)) / (1 - GeneralizationError D c (g j))) ≤
            Real.log ((0 : ℕ) / δ) / m} = Set.univ := by
      ext S; simp
    rw [this, measure_univ, ENNReal.toReal_one]; linarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set η := δ / K with hη
  have hη0 : 0 < η := by positivity
  have hlog : Real.log (1 / η) = Real.log (K / δ) := by rw [hη, one_div_div]
  set kl : Fin K → ℝ → ℝ := fun j q => q * Real.log (q / GeneralizationError D c (g j)) +
      (1 - q) * Real.log ((1 - q) / (1 - GeneralizationError D c (g j))) with hkl
  set E : Fin K → Set (Fin m → X) := fun j => {S | EmpiricalError S c (g j) ≤
      GeneralizationError D c (g j) → kl j (EmpiricalError S c (g j)) ≤ Real.log (K / δ) / m}
    with hE
  have himp : ∀ (P Q : (Fin m → X) → Prop),
      {S | P S → Q S} = {S | P S}ᶜ ∪ {S | Q S} := by
    intro P Q; ext S; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]; tauto
  have hEc : ∀ j, μ (E j)ᶜ ≤ ENNReal.ofReal η := by
    intro j
    have hr := emp_meas c (g j) (hA j) m
    have hklm : Measurable (fun S : Fin m → X => kl j (EmpiricalError S c (g j))) := by
      simp only [hkl]; fun_prop
    have hEm : MeasurableSet (E j) := by
      simp only [hE]
      rw [himp]
      exact (measurableSet_le hr measurable_const).compl.union
        (measurableSet_le hklm measurable_const)
    have h1 := holdout_error_kl_test_set_bound D c (g j) (hA j) m hm (hR1 j) η hη0
    rw [hlog] at h1
    exact compl_le_of_ge μ _ hEm η hη0.le h1
  apply prob_ge_one_sub_of_compl_le μ _ δ hδ0.le
  have hcompl : {S : Fin m → X | ∀ j : Fin K, EmpiricalError S c (g j) ≤
      GeneralizationError D c (g j) → kl j (EmpiricalError S c (g j)) ≤ Real.log (K / δ) / m}ᶜ =
      ⋃ j ∈ (Finset.univ : Finset (Fin K)), (E j)ᶜ := by
    ext S; simp [hE]
  change μ {S : Fin m → X | ∀ j : Fin K, EmpiricalError S c (g j) ≤
      GeneralizationError D c (g j) → kl j (EmpiricalError S c (g j)) ≤ Real.log (K / δ) / m}ᶜ ≤ _
  rw [hcompl]
  calc μ (⋃ j ∈ (Finset.univ : Finset (Fin K)), (E j)ᶜ)
      ≤ ∑ j ∈ (Finset.univ : Finset (Fin K)), μ (E j)ᶜ := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin K)), ENNReal.ofReal η :=
        Finset.sum_le_sum (fun j _ => hEc j)
    _ = ENNReal.ofReal δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hη]; field_simp
