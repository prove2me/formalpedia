-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_versus_srm_factor_three_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:15:55.645972+00:00
-- url     : https://prove2.me/submissions/ac5489dc-a014-4b85-972c-134df2f39b42

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le
import Theorems.hex_55.hex_3a.Thm_FoundationsML_ModelSelection_prod_measure_ge_of_sections

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.CVSAux

lemma emp_eq_ind {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h =
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
  classical
  unfold EmpiricalError
  congr 1
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma emp_mem01 {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 := by
  classical
  refine ⟨by unfold EmpiricalError; positivity, ?_⟩
  unfold EmpiricalError
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · rw [div_le_one (by exact_mod_cast hm)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

lemma emp_meas {X Y : Type*} [MeasurableSpace X] (c h : X → Y)
    (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) :
    Measurable (fun S : Fin m → X => EmpiricalError S c h) := by
  have : (fun S : Fin m → X => EmpiricalError S c h) = fun S =>
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
    funext S; exact emp_eq_ind S c h
  rw [this]
  refine Measurable.div_const (Finset.measurable_sum _ (fun i _ => ?_)) _
  exact (measurable_one.indicator hA).comp (measurable_pi_apply i)

lemma coord_integral {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    {m : ℕ} (f : X → ℝ) (hf : Measurable f) (i : Fin m) :
    ∫ S, f (S i) ∂(Measure.pi (fun _ : Fin m => D)) = ∫ x, f x ∂D := by
  have hmp := measurePreserving_eval (fun _ : Fin m => D) i
  have e := integral_map (μ := Measure.pi (fun _ : Fin m => D))
    (measurable_pi_apply (X := fun _ : Fin m => X) i).aemeasurable hf.aestronglyMeasurable
  rw [hmp.map_eq] at e
  exact e.symm

/-- The key exponential moment: `E exp((m/2)(R − 2R̂)) ≤ 1`. -/
lemma mgf_two_le_one {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    ∫ S, Real.exp ((m / 2 : ℝ) * (GeneralizationError D c h - 2 * EmpiricalError S c h))
      ∂(Measure.pi (fun _ : Fin m => D)) ≤ 1 := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set A := {x | h x ≠ c x} with hAdef
  set R := GeneralizationError D c h with hR
  set f : X → ℝ := A.indicator (1 : X → ℝ) with hf
  have hfm : Measurable f := measurable_one.indicator hA
  have hf01 : ∀ x, f x = 0 ∨ f x = 1 := by
    intro x; by_cases hx : x ∈ A <;> simp [hf, hx]
  have hRf : ∫ x, f x ∂D = R := by rw [hf, integral_indicator_one hA]; rfl
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set Z : Fin m → (Fin m → X) → ℝ := fun i S => f (S i) with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => hfm.comp (measurable_pi_apply i)
  have hind : iIndepFun Z μ :=
    iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ (x : X) => f x) (fun _ => hfm.aemeasurable)
  have hmgf1 : ∀ i, mgf (Z i) μ (-1) ≤ Real.exp (R * (Real.exp (-1) - 1)) := by
    intro i
    have hpt : ∀ x, Real.exp (-1 * f x) = 1 + (Real.exp (-1) - 1) * f x := by
      intro x; rcases hf01 x with h0 | h1
      · rw [h0]; simp
      · rw [h1]; ring_nf
    have : mgf (Z i) μ (-1) = 1 + (Real.exp (-1) - 1) * R := by
      unfold mgf
      have hc := coord_integral D (fun x => Real.exp (-1 * f x)) (by fun_prop) i
      simp only [hZ]
      rw [hc]
      simp_rw [hpt]
      have hfi : Integrable f D := (integrable_const (1 : ℝ)).indicator hA
      rw [integral_add (integrable_const _) (hfi.const_mul _)]
      rw [integral_const, integral_const_mul, hRf]; simp
    rw [this]
    have := Real.add_one_le_exp (R * (Real.exp (-1) - 1))
    linarith
  have hmgf : mgf (∑ i : Fin m, Z i) μ (-1) ≤ Real.exp (m * (R * (Real.exp (-1) - 1))) := by
    rw [hind.mgf_sum hZm Finset.univ]
    calc ∏ i : Fin m, mgf (Z i) μ (-1) ≤ ∏ _i : Fin m, Real.exp (R * (Real.exp (-1) - 1)) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmgf1 i)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hpt : ∀ S : Fin m → X, Real.exp ((m / 2 : ℝ) * (R - 2 * EmpiricalError S c h)) =
      Real.exp (m * R / 2) * Real.exp (-1 * (∑ i : Fin m, Z i) S) := by
    intro S
    rw [← Real.exp_add, emp_eq_ind, Finset.sum_apply]
    congr 1
    simp only [hZ, hf]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have h1 : ∫ S, Real.exp (-1 * (∑ i : Fin m, Z i) S) ∂μ = mgf (∑ i : Fin m, Z i) μ (-1) := rfl
  rw [h1]
  have he : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num; linarith
  calc Real.exp (m * R / 2) * mgf (∑ i : Fin m, Z i) μ (-1)
      ≤ Real.exp (m * R / 2) * Real.exp (m * (R * (Real.exp (-1) - 1))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (m * R / 2 + m * (R * (Real.exp (-1) - 1))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.2
        have : (m : ℝ) * R * (Real.exp (-1) - 1 / 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        nlinarith
    _ = 1 := Real.exp_zero

/-- Exponential-moment tail: `P[R − 2R̂ ≥ s] ≤ exp(−ms/2)`. -/
lemma tail_two {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (s : ℝ) :
    (Measure.pi (fun _ : Fin m => D)).real
        {S | s ≤ GeneralizationError D c h - 2 * EmpiricalError S c h} ≤
      Real.exp (-(m * s / 2)) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hr := emp_meas c h hA m
  have hEb : ∀ S : Fin m → X, 0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 :=
    fun S => emp_mem01 S c h
  set F : (Fin m → X) → ℝ := fun S => Real.exp ((m / 2 : ℝ) * (R - 2 * EmpiricalError S c h))
    with hF
  have hFint : Integrable F μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp ((m / 2 : ℝ) * R))
      (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have := (hEb S).1
    nlinarith
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall (fun S => (Real.exp_pos _).le)) hFint
    (Real.exp ((m / 2 : ℝ) * s))
  have h1 := mgf_two_le_one D c h hA m hm
  have hsub : {S : Fin m → X | s ≤ R - 2 * EmpiricalError S c h} ⊆
      {S | Real.exp ((m / 2 : ℝ) * s) ≤ F S} := by
    intro S hS
    simp only [Set.mem_setOf_eq] at hS ⊢
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : μ.real {S : Fin m → X | s ≤ R - 2 * EmpiricalError S c h} ≤
      μ.real {S | Real.exp ((m / 2 : ℝ) * s) ≤ F S} := measureReal_mono hsub
  have h3 : Real.exp ((m / 2 : ℝ) * s) *
      μ.real {S | Real.exp ((m / 2 : ℝ) * s) ≤ F S} ≤ 1 := hM.trans h1
  have h4 : μ.real {S | Real.exp ((m / 2 : ℝ) * s) ≤ F S} ≤ Real.exp (-(m * s / 2)) := by
    set P := μ.real {S | Real.exp ((m / 2 : ℝ) * s) ≤ F S} with hP
    have e : P = Real.exp (-(m * s / 2)) * (Real.exp ((m / 2 : ℝ) * s) * P) := by
      rw [← mul_assoc, ← Real.exp_add]
      rw [show -(m * s / 2) + (m / 2 : ℝ) * s = 0 by ring, Real.exp_zero, one_mul]
    rw [e]
    calc Real.exp (-(m * s / 2)) * (Real.exp ((m / 2 : ℝ) * s) * P)
        ≤ Real.exp (-(m * s / 2)) * 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (-(m * s / 2)) := mul_one _
  exact h2.trans h4

/-- Union bound with the exact value `ζ(2) = π²/6`. -/
lemma union_bound_zeta_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Set Ω)
    (a : ℝ) (ha : 0 ≤ a)
    (hA : ∀ k : ℕ, 1 ≤ k → μ (A k)ᶜ ≤ ENNReal.ofReal (a / (k : ℝ) ^ 2)) :
    μ (⋂ k : ℕ, A (k + 1))ᶜ ≤ ENNReal.ofReal (a * (Real.pi ^ 2 / 6)) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  have hsum' : Summable (fun n : ℕ => a * (1 / ((n : ℝ) + 1) ^ 2)) := h.summable.mul_left a
  rw [Set.compl_iInter]
  refine (measure_iUnion_le _).trans ?_
  calc ∑' k : ℕ, μ (A (k + 1))ᶜ ≤ ∑' k : ℕ, ENNReal.ofReal (a * (1 / ((k : ℝ) + 1) ^ 2)) := by
        apply ENNReal.tsum_le_tsum; intro k
        refine (hA (k + 1) (by omega)).trans (le_of_eq ?_)
        congr 1; push_cast; ring
    _ = ENNReal.ofReal (∑' k : ℕ, a * (1 / ((k : ℝ) + 1) ^ 2)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum').symm
    _ = ENNReal.ofReal (a * (Real.pi ^ 2 / 6)) := by
        rw [tsum_mul_left, h.tsum_eq]


/-- Upper-side exponential moment: `E exp((m/2)(R̂ − (3/2)R)) ≤ 1`. -/
lemma mgf_half_le_one {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    ∫ S, Real.exp ((m / 2 : ℝ) * (EmpiricalError S c h - 3 / 2 * GeneralizationError D c h))
      ∂(Measure.pi (fun _ : Fin m => D)) ≤ 1 := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set A := {x | h x ≠ c x} with hAdef
  set R := GeneralizationError D c h with hR
  set f : X → ℝ := A.indicator (1 : X → ℝ) with hf
  have hfm : Measurable f := measurable_one.indicator hA
  have hf01 : ∀ x, f x = 0 ∨ f x = 1 := by
    intro x; by_cases hx : x ∈ A <;> simp [hf, hx]
  have hRf : ∫ x, f x ∂D = R := by rw [hf, integral_indicator_one hA]; rfl
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set Z : Fin m → (Fin m → X) → ℝ := fun i S => f (S i) with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => hfm.comp (measurable_pi_apply i)
  have hind : iIndepFun Z μ :=
    iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ (x : X) => f x) (fun _ => hfm.aemeasurable)
  have hmgf1 : ∀ i, mgf (Z i) μ (1 / 2) ≤ Real.exp (R * (Real.exp (1 / 2) - 1)) := by
    intro i
    have hpt : ∀ x, Real.exp (1 / 2 * f x) = 1 + (Real.exp (1 / 2) - 1) * f x := by
      intro x; rcases hf01 x with h0 | h1
      · rw [h0]; simp
      · rw [h1]; ring_nf
    have : mgf (Z i) μ (1 / 2) = 1 + (Real.exp (1 / 2) - 1) * R := by
      unfold mgf
      have hc := coord_integral D (fun x => Real.exp (1 / 2 * f x)) (by fun_prop) i
      simp only [hZ]
      rw [hc]
      simp_rw [hpt]
      have hfi : Integrable f D := (integrable_const (1 : ℝ)).indicator hA
      rw [integral_add (integrable_const _) (hfi.const_mul _)]
      rw [integral_const, integral_const_mul, hRf]; simp
    rw [this]
    have := Real.add_one_le_exp (R * (Real.exp (1 / 2) - 1))
    linarith
  have hmgf : mgf (∑ i : Fin m, Z i) μ (1 / 2) ≤ Real.exp (m * (R * (Real.exp (1 / 2) - 1))) := by
    rw [hind.mgf_sum hZm Finset.univ]
    calc ∏ i : Fin m, mgf (Z i) μ (1 / 2) ≤ ∏ _i : Fin m, Real.exp (R * (Real.exp (1 / 2) - 1)) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmgf1 i)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hpt : ∀ S : Fin m → X, Real.exp ((m / 2 : ℝ) * (EmpiricalError S c h - 3 / 2 * R)) =
      Real.exp (-(3 / 4 * m * R)) * Real.exp (1 / 2 * (∑ i : Fin m, Z i) S) := by
    intro S
    rw [← Real.exp_add, emp_eq_ind, Finset.sum_apply]
    congr 1
    simp only [hZ, hf]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have h1 : ∫ S, Real.exp (1 / 2 * (∑ i : Fin m, Z i) S) ∂μ = mgf (∑ i : Fin m, Z i) μ (1 / 2) := rfl
  rw [h1]
  have he : Real.exp (1 / 2) ≤ 7 / 4 := by
    have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h3 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  calc Real.exp (-(3 / 4 * m * R)) * mgf (∑ i : Fin m, Z i) μ (1 / 2)
      ≤ Real.exp (-(3 / 4 * m * R)) * Real.exp (m * (R * (Real.exp (1 / 2) - 1))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(3 / 4 * m * R) + m * (R * (Real.exp (1 / 2) - 1))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.2
        have : (m : ℝ) * R * (Real.exp (1 / 2) - 7 / 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        nlinarith
    _ = 1 := Real.exp_zero

/-- Upper tail: `P[R̂ − (3/2)R ≥ t] ≤ exp(−mt/2)`. -/
lemma tail_up {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (t : ℝ) :
    (Measure.pi (fun _ : Fin m => D)).real
        {S | t ≤ EmpiricalError S c h - 3 / 2 * GeneralizationError D c h} ≤
      Real.exp (-(m * t / 2)) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hr := emp_meas c h hA m
  have hEb : ∀ S : Fin m → X, 0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 :=
    fun S => emp_mem01 S c h
  set F : (Fin m → X) → ℝ := fun S => Real.exp ((m / 2 : ℝ) * (EmpiricalError S c h - 3 / 2 * R))
    with hF
  have hFint : Integrable F μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp ((m / 2 : ℝ)))
      (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have := (hEb S).2
    have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
    nlinarith
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall (fun S => (Real.exp_pos _).le)) hFint
    (Real.exp ((m / 2 : ℝ) * t))
  have h1 := mgf_half_le_one D c h hA m hm
  have hsub : {S : Fin m → X | t ≤ EmpiricalError S c h - 3 / 2 * R} ⊆
      {S | Real.exp ((m / 2 : ℝ) * t) ≤ F S} := by
    intro S hS
    simp only [Set.mem_setOf_eq] at hS ⊢
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : μ.real {S : Fin m → X | t ≤ EmpiricalError S c h - 3 / 2 * R} ≤
      μ.real {S | Real.exp ((m / 2 : ℝ) * t) ≤ F S} := measureReal_mono hsub
  have h3 : Real.exp ((m / 2 : ℝ) * t) *
      μ.real {S | Real.exp ((m / 2 : ℝ) * t) ≤ F S} ≤ 1 := hM.trans h1
  have h4 : μ.real {S | Real.exp ((m / 2 : ℝ) * t) ≤ F S} ≤ Real.exp (-(m * t / 2)) := by
    set P := μ.real {S | Real.exp ((m / 2 : ℝ) * t) ≤ F S} with hP
    have e : P = Real.exp (-(m * t / 2)) * (Real.exp ((m / 2 : ℝ) * t) * P) := by
      rw [← mul_assoc, ← Real.exp_add]
      rw [show -(m * t / 2) + (m / 2 : ℝ) * t = 0 by ring, Real.exp_zero, one_mul]
    rw [e]
    calc Real.exp (-(m * t / 2)) * (Real.exp ((m / 2 : ℝ) * t) * P)
        ≤ Real.exp (-(m * t / 2)) * 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (-(m * t / 2)) := mul_one _
  exact h2.trans h4

end FoundationsML.ModelSelection.CVSAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.CVSAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (g : (Fin m1 → X) → ℕ → X → Y)
    (hA : ∀ S1 k, MeasurableSet {x | g S1 k x ≠ c x})
    (ksrm : (Fin m1 → X) → ℕ) (kcv : (Fin m1 → X) → (Fin m2 → X) → ℕ)
    (hkcv1 : ∀ S1 S2, 1 ≤ kcv S1 S2)
    (hkcv : ∀ S1 S2, EmpiricalError S2 c (g S1 (kcv S1 S2)) ≤ EmpiricalError S2 c (g S1 (ksrm S1)))
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) |
          GeneralizationError D c (g p.1 (kcv p.1 p.2)) ≤
            3 * GeneralizationError D c (g p.1 (ksrm p.1)) +
            2 * Real.log (Real.pi ^ 2 * (kcv p.1 p.2 : ℝ) ^ 2 / (3 * δ)) / m2 +
            4 * Real.log (2 / δ) / m2}).toReal := by
  set ν := Measure.pi (fun _ : Fin m2 => D) with hν
  set μ := Measure.prod (Measure.pi (fun _ : Fin m1 => D)) ν with hμ
  set E := {p : (Fin m1 → X) × (Fin m2 → X) |
          GeneralizationError D c (g p.1 (kcv p.1 p.2)) ≤
            3 * GeneralizationError D c (g p.1 (ksrm p.1)) +
            2 * Real.log (Real.pi ^ 2 * (kcv p.1 p.2 : ℝ) ^ 2 / (3 * δ)) / m2 +
            4 * Real.log (2 / δ) / m2} with hE
  have hm2r : (0 : ℝ) < m2 := by exact_mod_cast hm2
  have hpi : 0 < Real.pi := Real.pi_pos
  set a : ℝ := 3 * δ / Real.pi ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have hsec : ∀ S1 : Fin m1 → X, ENNReal.ofReal (1 - δ) ≤ ν (Prod.mk S1 ⁻¹' E) := by
    intro S1
    set A : ℕ → Set (Fin m2 → X) := fun k => {S2 | GeneralizationError D c (g S1 k) ≤
        2 * EmpiricalError S2 c (g S1 k) +
          2 * Real.log (Real.pi ^ 2 * k ^ 2 / (3 * δ)) / m2} with hAdef
    have hAk : ∀ k : ℕ, 1 ≤ k → ν (A k)ᶜ ≤ ENNReal.ofReal (a / (k : ℝ) ^ 2) := by
      intro k hk
      have hkr : (0 : ℝ) < k := by exact_mod_cast hk
      set s := 2 * Real.log (Real.pi ^ 2 * k ^ 2 / (3 * δ)) / m2 with hs
      have hes : Real.exp (-(m2 * s / 2)) = a / (k : ℝ) ^ 2 := by
        rw [hs, show (m2 : ℝ) * (2 * Real.log (Real.pi ^ 2 * k ^ 2 / (3 * δ)) / m2) / 2 =
            Real.log (Real.pi ^ 2 * k ^ 2 / (3 * δ)) by field_simp,
          Real.exp_neg, Real.exp_log (by positivity), inv_div, ha]
        field_simp
      have hT := tail_two D c (g S1 k) (hA S1 k) m2 hm2 s
      rw [hes] at hT
      have hsub : (A k)ᶜ ⊆ {S2 | s ≤ GeneralizationError D c (g S1 k) -
          2 * EmpiricalError S2 c (g S1 k)} := by
        intro S2 hS2
        simp only [hAdef, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hS2 ⊢
        linarith
      refine (measure_mono hsub).trans ?_
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hT
    have hU := union_bound_zeta_two ν A a ha0 hAk
    have haπ : a * (Real.pi ^ 2 / 6) = δ / 2 := by rw [ha]; field_simp; ring
    rw [haπ] at hU
    -- upper tail for the SRM hypothesis
    set t := 2 * Real.log (2 / δ) / m2 with ht
    set B : Set (Fin m2 → X) := {S2 | EmpiricalError S2 c (g S1 (ksrm S1)) <
        3 / 2 * GeneralizationError D c (g S1 (ksrm S1)) + t} with hB
    have hBc : ν Bᶜ ≤ ENNReal.ofReal (δ / 2) := by
      have het : Real.exp (-(m2 * t / 2)) = δ / 2 := by
        rw [ht, show (m2 : ℝ) * (2 * Real.log (2 / δ) / m2) / 2 = Real.log (2 / δ) by field_simp,
          Real.exp_neg, Real.exp_log (by positivity), inv_div]
      have hT := tail_up D c (g S1 (ksrm S1)) (hA S1 (ksrm S1)) m2 hm2 t
      rw [het] at hT
      have hsub : Bᶜ ⊆ {S2 | t ≤ EmpiricalError S2 c (g S1 (ksrm S1)) -
          3 / 2 * GeneralizationError D c (g S1 (ksrm S1))} := by
        intro S2 hS2
        simp only [hB, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hS2 ⊢
        linarith
      refine (measure_mono hsub).trans ?_
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hT
    have hsub : (⋂ k : ℕ, A (k + 1)) ∩ B ⊆ Prod.mk S1 ⁻¹' E := by
      rintro S2 ⟨hS2, hS2B⟩
      simp only [Set.mem_iInter] at hS2
      simp only [hB, Set.mem_setOf_eq] at hS2B
      simp only [Set.mem_preimage, hE, Set.mem_setOf_eq]
      obtain ⟨n, hn⟩ : ∃ n, kcv S1 S2 = n + 1 := ⟨kcv S1 S2 - 1, by have := hkcv1 S1 S2; omega⟩
      have h1 := hS2 n
      simp only [hAdef, Set.mem_setOf_eq] at h1
      rw [← hn] at h1
      have h2 := hkcv S1 S2
      have : 4 * Real.log (2 / δ) / m2 = 2 * t := by rw [ht]; ring
      rw [this]
      linarith
    have hcompl : ν (Prod.mk S1 ⁻¹' E)ᶜ ≤ ENNReal.ofReal δ := by
      calc ν (Prod.mk S1 ⁻¹' E)ᶜ ≤ ν ((⋂ k : ℕ, A (k + 1))ᶜ ∪ Bᶜ) := by
            apply measure_mono
            rw [← Set.compl_inter]
            exact Set.compl_subset_compl.2 hsub
        _ ≤ ν (⋂ k : ℕ, A (k + 1))ᶜ + ν Bᶜ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hU hBc
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    have hp := prob_ge_one_sub_of_compl_le ν (Prod.mk S1 ⁻¹' E) δ hδ0.le hcompl
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hp
  have key := prod_measure_ge_of_sections (Measure.pi (fun _ : Fin m1 => D)) ν E _ hsec
  rw [measure_univ, mul_one] at key
  have hfin : μ E ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc μ E ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 key
