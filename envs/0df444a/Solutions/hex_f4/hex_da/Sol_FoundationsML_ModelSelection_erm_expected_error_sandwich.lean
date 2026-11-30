-- Prove2me | solution 1 for FoundationsML.ModelSelection.erm_expected_error_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:36:33.470049+00:00
-- url     : https://prove2.me/submissions/44ba3785-bcd4-4a50-bd2f-0d1be7946be7

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory Classical

namespace FoundationsML.ModelSelection.EX41Aux

lemma gen_nonneg {X Y : Type*} [MeasurableSpace X] (D : Measure X) (c h : X → Y) :
    0 ≤ GeneralizationError D c h := ENNReal.toReal_nonneg

lemma emp_eq {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h =
      (∑ i : Fin m, (if h (S i) ≠ c (S i) then (1 : ℝ) else 0)) / (m : ℝ) := by
  classical
  unfold EmpiricalError
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma emp_nonneg {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    0 ≤ EmpiricalError S c h := by unfold EmpiricalError; positivity

lemma emp_le_one {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h ≤ 1 := by
  classical
  unfold EmpiricalError
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · rw [div_le_one (by exact_mod_cast hm)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- `E_S[R̂_S(h)] = R(h)`. -/
lemma expected_emp {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    ∫ S, EmpiricalError S c h ∂(Measure.pi (fun _ : Fin m => D)) =
      GeneralizationError D c h := by
  set μ := Measure.pi (fun _ : Fin m => D)
  have key : ∀ i : Fin m,
      ∫ S, (if h (S i) ≠ c (S i) then (1 : ℝ) else 0) ∂μ = GeneralizationError D c h := by
    intro i
    have hs : MeasurableSet {S : Fin m → X | h (S i) ≠ c (S i)} :=
      (measurable_pi_apply (X := fun _ : Fin m => X) i) hA
    have e : (fun S : Fin m → X => if h (S i) ≠ c (S i) then (1 : ℝ) else 0) =
        {S : Fin m → X | h (S i) ≠ c (S i)}.indicator 1 := by
      funext S; simp [Set.indicator]
    rw [e, integral_indicator_one hs]
    have hmp := measurePreserving_eval (fun _ : Fin m => D) i
    have : {S : Fin m → X | h (S i) ≠ c (S i)} = Function.eval i ⁻¹' {x | h x ≠ c x} := rfl
    rw [Measure.real, this, hmp.measure_preimage hA.nullMeasurableSet]
    rfl
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun S : Fin m → X => if h (S i) ≠ c (S i) then (1 : ℝ) else 0) μ := by
    intro i _
    have hs : MeasurableSet {S : Fin m → X | h (S i) ≠ c (S i)} :=
      (measurable_pi_apply (X := fun _ : Fin m => X) i) hA
    exact (integrable_const (1 : ℝ)).mono'
      ((Measurable.ite hs measurable_const measurable_const).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun S => by split_ifs <;> simp))
  simp_rw [emp_eq]
  rw [integral_div, integral_finsetSum _ hint]
  simp_rw [key]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end FoundationsML.ModelSelection.EX41Aux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.EX41Aux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (H : Set (X → Y)) (hH : H.Nonempty) (m : ℕ)
    (hERM : (Fin m → X) → (X → Y))
    (hERM_mem : ∀ S, hERM S ∈ H)
    (hERM_min : ∀ S, ∀ h ∈ H, EmpiricalError S c (hERM S) ≤ EmpiricalError S c h)
    (hH_meas : ∀ h ∈ H, MeasurableSet {x | h x ≠ c x})
    (hR_meas : Measurable (fun S : Fin m → X => GeneralizationError D c (hERM S))) :
    ∫ S, EmpiricalError S c (hERM S) ∂(Measure.pi (fun _ : Fin m => D)) ≤
        sInf (GeneralizationError D c '' H) ∧
      sInf (GeneralizationError D c '' H) ≤
        ∫ S, GeneralizationError D c (hERM S) ∂(Measure.pi (fun _ : Fin m => D)) := by
  set μ := Measure.pi (fun _ : Fin m => D)
  have hbdd : BddBelow (GeneralizationError D c '' H) :=
    ⟨0, by rintro _ ⟨h, _, rfl⟩; exact gen_nonneg D c h⟩
  constructor
  · refine le_csInf (hH.image _) ?_
    rintro _ ⟨h, hh, rfl⟩
    by_cases hint : Integrable (fun S : Fin m → X => EmpiricalError S c (hERM S)) μ
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        have : (fun S : Fin 0 → X => EmpiricalError S c (hERM S)) = fun _ => 0 := by
          funext S; simp [EmpiricalError]
        rw [this, integral_zero]; exact gen_nonneg D c h
      · rw [← expected_emp D c h (hH_meas h hh) m hm]
        refine integral_mono hint ?_ (fun S => hERM_min S h hh)
        rw [← integrable_congr (Filter.Eventually.of_forall (fun S => (emp_eq S c h).symm))]
        refine Integrable.div_const ?_ _
        refine integrable_finsetSum _ (fun i _ => ?_)
        have hs : MeasurableSet {S : Fin m → X | h (S i) ≠ c (S i)} :=
          (measurable_pi_apply (X := fun _ : Fin m => X) i) (hH_meas h hh)
        exact (integrable_const (1 : ℝ)).mono'
          ((Measurable.ite hs measurable_const measurable_const).aestronglyMeasurable)
          (Filter.Eventually.of_forall (fun S => by split_ifs <;> simp))
    · rw [integral_undef hint]; exact gen_nonneg D c h
  · have hle : ∀ S, sInf (GeneralizationError D c '' H) ≤ GeneralizationError D c (hERM S) :=
      fun S => csInf_le hbdd ⟨hERM S, hERM_mem S, rfl⟩
    have hint : Integrable (fun S : Fin m → X => GeneralizationError D c (hERM S)) μ := by
      refine (integrable_const (1 : ℝ)).mono' hR_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun S => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (gen_nonneg D c _)]
      unfold GeneralizationError
      calc (D {x | hERM S x ≠ c x}).toReal ≤ (1 : ENNReal).toReal :=
            ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        _ = 1 := ENNReal.toReal_one
    calc sInf (GeneralizationError D c '' H)
        = ∫ _S, sInf (GeneralizationError D c '' H) ∂μ := by simp
      _ ≤ ∫ S, GeneralizationError D c (hERM S) ∂μ :=
          integral_mono (integrable_const _) hint hle
