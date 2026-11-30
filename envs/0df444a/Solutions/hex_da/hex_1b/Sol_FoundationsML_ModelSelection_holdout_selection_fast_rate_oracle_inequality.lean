-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_selection_fast_rate_oracle_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:08:56.862243+00:00
-- url     : https://prove2.me/submissions/fe8798f9-da1e-4f2e-bbd1-1f6cb02dc36c

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_21.hex_62.Thm_FoundationsML_ModelSelection_holdout_error_empirical_relative_bound
import Theorems.hex_27.hex_68.Thm_FoundationsML_ModelSelection_holdout_error_bernstein_upper_bound
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.MCOAux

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

/-- From `P(E) ≥ 1 - η` for a measurable `E` to `P(Eᶜ) ≤ η`. -/
lemma compl_le_of_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (hE : MeasurableSet E) (η : ℝ) (hη : 0 ≤ η) (h : 1 - η ≤ (μ E).toReal) :
    μ Eᶜ ≤ ENNReal.ofReal η := by
  rw [prob_compl_eq_one_sub hE, ENNReal.le_ofReal_iff_toReal_le (by simp) hη,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

/-- The deterministic chain behind the oracle inequality. -/
lemma chain (Rg rg rj Rj a : ℝ) (hrg : 0 ≤ rg) (hRj : 0 ≤ Rj) (ha : 0 ≤ a)
    (h1 : Rg ≤ rg + Real.sqrt (2 * rg * a) + 2 * a) (h2 : rg ≤ rj)
    (h3 : rj ≤ Rj + Real.sqrt (2 * Rj * a) + a) :
    Rg ≤ Rj + 2 * Real.sqrt (2 * Rj * a) + 5 * a := by
  set p := Real.sqrt (2 * Rj * a) with hp
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = 2 * Rj * a := Real.sq_sqrt (by positivity)
  have hs : Real.sqrt (2 * rg * a) ≤ p + 2 * a := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have : 2 * rg * a ≤ 2 * (Rj + p + a) * a :=
      mul_le_mul_of_nonneg_right (by linarith) ha
    nlinarith [mul_nonneg hp0 ha]
  linarith

end FoundationsML.ModelSelection.MCOAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.MCOAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ j : Fin K, GeneralizationError D c (g (sel S)) ≤ GeneralizationError D c (g j) +
          2 * Real.sqrt (2 * GeneralizationError D c (g j) * Real.log (2 * K / δ) / m) +
          5 * Real.log (2 * K / δ) / m}).toReal := by
  classical
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have : {S : Fin m → X | ∀ j : Fin 0, GeneralizationError D c (g (sel S)) ≤
        GeneralizationError D c (g j) +
          2 * Real.sqrt (2 * GeneralizationError D c (g j) * Real.log (2 * (0 : ℕ) / δ) / m) +
          5 * Real.log (2 * (0 : ℕ) / δ) / m} = Set.univ := by
      ext S; simp
    rw [this, measure_univ, ENNReal.toReal_one]; linarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set L := Real.log (2 * K / δ) with hL
  set η := δ / (2 * K) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hlog : Real.log (1 / η) = L := by rw [hη, one_div_div]
  have hL0 : 0 ≤ L := by rw [← hlog]; exact Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
  -- the two families of good events
  set E : Fin K → Set (Fin m → X) := fun j => {S | GeneralizationError D c (g j) ≤
      EmpiricalError S c (g j) + Real.sqrt (2 * EmpiricalError S c (g j) * L / m) +
      2 * L / m} with hE
  set F : Fin K → Set (Fin m → X) := fun j => {S | EmpiricalError S c (g j) ≤
      GeneralizationError D c (g j) + Real.sqrt (2 * GeneralizationError D c (g j) * L / m) +
      L / m} with hF
  have hEc : ∀ j, μ (E j)ᶜ ≤ ENNReal.ofReal η := by
    intro j
    have hr := emp_meas c (g j) (hA j) m
    have hm' : MeasurableSet (E j) := measurableSet_le measurable_const
      ((hr.add ((hr.const_mul 2 |>.mul_const _ |>.div_const _).sqrt)).add measurable_const)
    have h1 := holdout_error_empirical_relative_bound D c (g j) (hA j) m hm η hη0 hη1
    rw [hlog] at h1
    exact compl_le_of_ge μ _ hm' η hη0.le h1
  have hFc : ∀ j, μ (F j)ᶜ ≤ ENNReal.ofReal η := by
    intro j
    have hr := emp_meas c (g j) (hA j) m
    have hm' : MeasurableSet (F j) := measurableSet_le hr measurable_const
    have h1 := holdout_error_bernstein_upper_bound D c (g j) (hA j) m hm η hη0 hη1
    rw [hlog] at h1
    exact compl_le_of_ge μ _ hm' η hη0.le h1
  apply prob_ge_one_sub_of_compl_le μ _ δ hδ0.le
  have hsub : {S : Fin m → X | ∀ j : Fin K, GeneralizationError D c (g (sel S)) ≤
      GeneralizationError D c (g j) +
        2 * Real.sqrt (2 * GeneralizationError D c (g j) * L / m) + 5 * L / m}ᶜ ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin K)), ((E j)ᶜ ∪ (F j)ᶜ) := by
    intro S hS
    by_contra hno
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_union,
      Set.mem_compl_iff, not_exists, not_or, not_not] at hno
    apply hS
    intro j
    have hE' := (hno (sel S)).1
    have hF' := (hno j).2
    simp only [hE, hF, Set.mem_setOf_eq] at hE' hF'
    have hrg : 0 ≤ EmpiricalError S c (g (sel S)) := by unfold EmpiricalError; positivity
    have hRj : 0 ≤ GeneralizationError D c (g j) := ENNReal.toReal_nonneg
    have e1 : ∀ x : ℝ, 2 * x * L / m = 2 * x * (L / m) := fun x => by ring
    rw [e1] at hE' hF' ⊢
    have := chain _ _ _ _ (L / m) hrg hRj (by positivity)
      (by convert hE' using 2; ring) (hsel S j) hF'
    convert this using 2; ring
  calc μ _ ≤ μ (⋃ j ∈ (Finset.univ : Finset (Fin K)), ((E j)ᶜ ∪ (F j)ᶜ)) := measure_mono hsub
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin K)), μ ((E j)ᶜ ∪ (F j)ᶜ) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin K)), (ENNReal.ofReal η + ENNReal.ofReal η) :=
        Finset.sum_le_sum (fun j _ => (measure_union_le _ _).trans (add_le_add (hEc j) (hFc j)))
    _ = ENNReal.ofReal δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_add hη0.le hη0.le, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hη]; field_simp; ring
