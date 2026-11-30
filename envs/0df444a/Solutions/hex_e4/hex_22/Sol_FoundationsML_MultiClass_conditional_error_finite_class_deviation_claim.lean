-- Prove2me | solution 1 for FoundationsML.MultiClass.conditional_error_finite_class_deviation_claim
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:47:28.834359+00:00
-- url     : https://prove2.me/submissions/7b2c8c0a-a0d7-4254-9712-5b8451a83c4e

import Mathlib

open MeasureTheory ProbabilityTheory Finset

theorem solution : ¬ (∀ {Ω 𝒵 𝒞 ℋ : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒵] [Fintype 𝒞] [Fintype ℋ]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (Z : Fin m → Ω → 𝒵)
    (_hZ : ∀ i, Measurable (Z i)) (_hind : iIndepFun Z P) (D : Measure 𝒵) [IsProbabilityMeasure D]
    (_hD : ∀ i, P.map (Z i) = D)
    (cond : 𝒞 → Set 𝒵) (_hcond : ∀ c, MeasurableSet (cond c))
    (err : ℋ → Set 𝒵) (_herr : ∀ h, MeasurableSet (err h))
    (δ : ℝ) (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1),
    P {ω | ∃ c h, 0 < ∑ i, (cond c).indicator (fun _ => (1 : ℝ)) (Z i ω) ∧
        Real.sqrt ((Real.log (Fintype.card 𝒞) + Real.log (Fintype.card ℋ) + Real.log (1 / δ)) /
          (∑ i, (cond c).indicator (fun _ => (1 : ℝ)) (Z i ω))) ≤
        |D.real (cond c ∩ err h) / D.real (cond c) -
          (∑ i, (cond c).indicator (fun _ => (1 : ℝ)) (Z i ω) *
              (err h).indicator (fun _ => (1 : ℝ)) (Z i ω)) /
            (∑ i, (cond c).indicator (fun _ => (1 : ℝ)) (Z i ω))|} ≤ ENNReal.ofReal δ) := by
  intro H
  set μ : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure with hμ
  have hT := @H Bool Bool Unit Unit _ _ _ _ μ _ 1 (fun _ => id) (fun _ => measurable_id)
    (iIndepFun.of_subsingleton) μ _ (fun _ => Measure.map_id) (fun _ => Set.univ)
    (fun _ => MeasurableSet.univ) (fun _ => {true}) (fun _ => measurableSet_singleton _)
    (9 / 10) (by norm_num) (by norm_num)
  have hsing : μ.real {true} = 1 / 2 := by
    rw [measureReal_def, hμ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply]
    simp
  have huniv : μ.real Set.univ = 1 := by rw [measureReal_def, measure_univ]; rfl
  have hlog : Real.log (1 / (9 / 10 : ℝ)) ≤ 1 / 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (9 / 10) by norm_num)
    linarith [show (1 : ℝ) / (9 / 10) - 1 = 1 / 9 by norm_num]
  have hsq : Real.sqrt (Real.log (1 / (9 / 10 : ℝ))) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hev : {ω : Bool | ∃ (c : Unit) (h : Unit),
      0 < ∑ i : Fin 1, (Set.univ : Set Bool).indicator (fun _ => (1 : ℝ)) (id ω) ∧
        Real.sqrt ((Real.log (Fintype.card Unit) + Real.log (Fintype.card Unit) +
            Real.log (1 / (9 / 10 : ℝ))) /
          (∑ i : Fin 1, (Set.univ : Set Bool).indicator (fun _ => (1 : ℝ)) (id ω))) ≤
        |μ.real (Set.univ ∩ {true}) / μ.real Set.univ -
          (∑ i : Fin 1, (Set.univ : Set Bool).indicator (fun _ => (1 : ℝ)) (id ω) *
              ({true} : Set Bool).indicator (fun _ => (1 : ℝ)) (id ω)) /
            (∑ i : Fin 1, (Set.univ : Set Bool).indicator (fun _ => (1 : ℝ)) (id ω))|} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Set.univ_inter, Set.indicator_univ,
      Fintype.card_unit, Nat.cast_one, Real.log_one, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, one_smul, div_one, hsing, huniv, id, exists_const]
    refine ⟨by norm_num, ?_⟩
    cases ω
    · simp only [Set.indicator, Set.mem_singleton_iff, Bool.false_eq_true, if_false, mul_zero]
      rw [show (1 / 2 : ℝ) - 0 = 1 / 2 by norm_num, abs_of_pos (by norm_num)]; exact hsq
    · simp only [Set.indicator, Set.mem_singleton_iff, if_true, mul_one]
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, abs_neg, abs_of_pos (by norm_num)]; exact hsq
  have : μ Set.univ ≤ ENNReal.ofReal (9 / 10) := by
    convert hT using 2
    exact hev.symm
  rw [measure_univ] at this
  have h2 : ENNReal.ofReal (9 / 10) < 1 := by
    rw [ENNReal.ofReal_lt_one]; norm_num
  exact absurd this (not_le.2 h2)
