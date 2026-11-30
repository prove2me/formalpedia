-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_prior_weighted_one_plus_eps_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:29.841214+00:00
-- url     : https://prove2.me/submissions/305ea2f2-550f-4c4c-a3a8-fd7664e4d739

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.SPEAux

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

/-- Generalized exponential moment: if `exp(−t a) ≤ 1 − t`, then `E exp(m t (R − a R̂)) ≤ 1`. -/
lemma mgf_gen_le_one {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (t a : ℝ)
    (hta : Real.exp (-(t * a)) ≤ 1 - t) :
    ∫ S, Real.exp ((m * t : ℝ) * (GeneralizationError D c h - a * EmpiricalError S c h))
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
  set u : ℝ := -(t * a) with hu
  have hmgf1 : ∀ i, mgf (Z i) μ u ≤ Real.exp (R * (Real.exp u - 1)) := by
    intro i
    have hpt : ∀ x, Real.exp (u * f x) = 1 + (Real.exp u - 1) * f x := by
      intro x; rcases hf01 x with h0 | h1
      · rw [h0]; simp
      · rw [h1]; ring_nf
    have : mgf (Z i) μ u = 1 + (Real.exp u - 1) * R := by
      unfold mgf
      have hc := coord_integral D (fun x => Real.exp (u * f x)) (by fun_prop) i
      simp only [hZ]
      rw [hc]
      simp_rw [hpt]
      have hfi : Integrable f D := (integrable_const (1 : ℝ)).indicator hA
      rw [integral_add (integrable_const _) (hfi.const_mul _)]
      rw [integral_const, integral_const_mul, hRf]; simp
    rw [this]
    have := Real.add_one_le_exp (R * (Real.exp u - 1))
    linarith
  have hmgf : mgf (∑ i : Fin m, Z i) μ u ≤ Real.exp (m * (R * (Real.exp u - 1))) := by
    rw [hind.mgf_sum hZm Finset.univ]
    calc ∏ i : Fin m, mgf (Z i) μ u ≤ ∏ _i : Fin m, Real.exp (R * (Real.exp u - 1)) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmgf1 i)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hpt : ∀ S : Fin m → X, Real.exp ((m * t : ℝ) * (R - a * EmpiricalError S c h)) =
      Real.exp (m * t * R) * Real.exp (u * (∑ i : Fin m, Z i) S) := by
    intro S
    rw [← Real.exp_add, emp_eq_ind, Finset.sum_apply]
    congr 1
    simp only [hZ, hf, hu]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have h1 : ∫ S, Real.exp (u * (∑ i : Fin m, Z i) S) ∂μ = mgf (∑ i : Fin m, Z i) μ u := rfl
  rw [h1]
  calc Real.exp (m * t * R) * mgf (∑ i : Fin m, Z i) μ u
      ≤ Real.exp (m * t * R) * Real.exp (m * (R * (Real.exp u - 1))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (m * t * R + m * (R * (Real.exp u - 1))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.2
        have : (m : ℝ) * R * (Real.exp u - 1 + t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by rw [hu]; linarith)
        nlinarith
    _ = 1 := Real.exp_zero

/-- Tail: `P[R − a R̂ ≥ s] ≤ exp(−m t s)` when `exp(−t a) ≤ 1 − t`, `t > 0`. -/
lemma tail_gen {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (t a : ℝ)
    (ht : 0 < t) (ha : 0 ≤ a) (hta : Real.exp (-(t * a)) ≤ 1 - t) (s : ℝ) :
    (Measure.pi (fun _ : Fin m => D)).real
        {S | s ≤ GeneralizationError D c h - a * EmpiricalError S c h} ≤
      Real.exp (-(m * t * s)) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hr := emp_meas c h hA m
  have hEb : ∀ S : Fin m → X, 0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 :=
    fun S => emp_mem01 S c h
  set F : (Fin m → X) → ℝ := fun S => Real.exp ((m * t : ℝ) * (R - a * EmpiricalError S c h))
    with hF
  have hFint : Integrable F μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp ((m * t : ℝ) * R))
      (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have := (hEb S).1
    have hmt : (0 : ℝ) ≤ m * t := by positivity
    have : 0 ≤ a * EmpiricalError S c h := mul_nonneg ha this
    nlinarith
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall (fun S => (Real.exp_pos _).le)) hFint
    (Real.exp ((m * t : ℝ) * s))
  have h1 := mgf_gen_le_one D c h hA m hm t a hta
  have hsub : {S : Fin m → X | s ≤ R - a * EmpiricalError S c h} ⊆
      {S | Real.exp ((m * t : ℝ) * s) ≤ F S} := by
    intro S hS
    simp only [Set.mem_setOf_eq] at hS ⊢
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : μ.real {S : Fin m → X | s ≤ R - a * EmpiricalError S c h} ≤
      μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} := measureReal_mono hsub
  have h3 : Real.exp ((m * t : ℝ) * s) *
      μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} ≤ 1 := hM.trans h1
  have h4 : μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} ≤ Real.exp (-(m * t * s)) := by
    set P := μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} with hP
    have e : P = Real.exp (-(m * t * s)) * (Real.exp ((m * t : ℝ) * s) * P) := by
      rw [← mul_assoc, ← Real.exp_add]
      rw [show -(m * t * s) + (m * t : ℝ) * s = 0 by ring, Real.exp_zero, one_mul]
    rw [e]
    calc Real.exp (-(m * t * s)) * (Real.exp ((m * t : ℝ) * s) * P)
        ≤ Real.exp (-(m * t * s)) * 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (-(m * t * s)) := mul_one _
  exact h2.trans h4

/-- `exp(−x) ≤ 1 − x + x²/2` for `x ≥ 0`. -/
lemma exp_neg_le_quad (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun y => 1 - y + y ^ 2 / 2 - Real.exp (-y)
  have hd : ∀ y, HasDerivAt f (-1 + y + Real.exp (-y)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (-1 + y) y := by
      have := ((hasDerivAt_id y).const_sub 1).add ((hasDerivAt_pow 2 y).div_const 2)
      exact this.congr_deriv (by simp)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) y := by
      have := (hasDerivAt_neg y).exp
      exact this.congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun y _ => (hd y).continuousAt.continuousWithinAt)
    · exact (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hd y).deriv]
      have := Real.add_one_le_exp (-y)
      linarith
  have := hmono (Set.self_mem_Ici) hx hx
  simp only [f] at this
  simp at this
  linarith


/-- Upper-side generalized exponential moment: if `exp t ≤ 1 + t b`, `E exp(m t (R̂ − b R)) ≤ 1`. -/
lemma mgf_up_gen_le_one {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (t b : ℝ)
    (htb : Real.exp t ≤ 1 + t * b) :
    ∫ S, Real.exp ((m * t : ℝ) * (EmpiricalError S c h - b * GeneralizationError D c h))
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
  have hmgf1 : ∀ i, mgf (Z i) μ t ≤ Real.exp (R * (Real.exp t - 1)) := by
    intro i
    have hpt : ∀ x, Real.exp (t * f x) = 1 + (Real.exp t - 1) * f x := by
      intro x; rcases hf01 x with h0 | h1
      · rw [h0]; simp
      · rw [h1]; ring_nf
    have : mgf (Z i) μ t = 1 + (Real.exp t - 1) * R := by
      unfold mgf
      have hc := coord_integral D (fun x => Real.exp (t * f x)) (by fun_prop) i
      simp only [hZ]
      rw [hc]
      simp_rw [hpt]
      have hfi : Integrable f D := (integrable_const (1 : ℝ)).indicator hA
      rw [integral_add (integrable_const _) (hfi.const_mul _)]
      rw [integral_const, integral_const_mul, hRf]; simp
    rw [this]
    have := Real.add_one_le_exp (R * (Real.exp t - 1))
    linarith
  have hmgf : mgf (∑ i : Fin m, Z i) μ t ≤ Real.exp (m * (R * (Real.exp t - 1))) := by
    rw [hind.mgf_sum hZm Finset.univ]
    calc ∏ i : Fin m, mgf (Z i) μ t ≤ ∏ _i : Fin m, Real.exp (R * (Real.exp t - 1)) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmgf1 i)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hpt : ∀ S : Fin m → X, Real.exp ((m * t : ℝ) * (EmpiricalError S c h - b * R)) =
      Real.exp (-(m * t * b * R)) * Real.exp (t * (∑ i : Fin m, Z i) S) := by
    intro S
    rw [← Real.exp_add, emp_eq_ind, Finset.sum_apply]
    congr 1
    simp only [hZ, hf]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have h1 : ∫ S, Real.exp (t * (∑ i : Fin m, Z i) S) ∂μ = mgf (∑ i : Fin m, Z i) μ t := rfl
  rw [h1]
  calc Real.exp (-(m * t * b * R)) * mgf (∑ i : Fin m, Z i) μ t
      ≤ Real.exp (-(m * t * b * R)) * Real.exp (m * (R * (Real.exp t - 1))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(m * t * b * R) + m * (R * (Real.exp t - 1))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.2
        have : (m : ℝ) * R * (Real.exp t - 1 - t * b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        nlinarith
    _ = 1 := Real.exp_zero

/-- Upper tail: `P[R̂ − b R ≥ s] ≤ exp(−m t s)` when `exp t ≤ 1 + t b`, `t > 0`, `b ≥ 0`. -/
lemma tail_up_gen {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (t b : ℝ)
    (ht : 0 < t) (hb : 0 ≤ b) (htb : Real.exp t ≤ 1 + t * b) (s : ℝ) :
    (Measure.pi (fun _ : Fin m => D)).real
        {S | s ≤ EmpiricalError S c h - b * GeneralizationError D c h} ≤
      Real.exp (-(m * t * s)) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hr := emp_meas c h hA m
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hEb : ∀ S : Fin m → X, 0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 :=
    fun S => emp_mem01 S c h
  set F : (Fin m → X) → ℝ := fun S => Real.exp ((m * t : ℝ) * (EmpiricalError S c h - b * R))
    with hF
  have hFint : Integrable F μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp ((m * t : ℝ)))
      (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have := (hEb S).2
    have hmt : (0 : ℝ) ≤ m * t := by positivity
    have : 0 ≤ b * R := mul_nonneg hb hR0
    nlinarith
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall (fun S => (Real.exp_pos _).le)) hFint
    (Real.exp ((m * t : ℝ) * s))
  have h1 := mgf_up_gen_le_one D c h hA m hm t b htb
  have hsub : {S : Fin m → X | s ≤ EmpiricalError S c h - b * R} ⊆
      {S | Real.exp ((m * t : ℝ) * s) ≤ F S} := by
    intro S hS
    simp only [Set.mem_setOf_eq] at hS ⊢
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : μ.real {S : Fin m → X | s ≤ EmpiricalError S c h - b * R} ≤
      μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} := measureReal_mono hsub
  have h3 : Real.exp ((m * t : ℝ) * s) *
      μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} ≤ 1 := hM.trans h1
  have h4 : μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} ≤ Real.exp (-(m * t * s)) := by
    set P := μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} with hP
    have e : P = Real.exp (-(m * t * s)) * (Real.exp ((m * t : ℝ) * s) * P) := by
      rw [← mul_assoc, ← Real.exp_add]
      rw [show -(m * t * s) + (m * t : ℝ) * s = 0 by ring, Real.exp_zero, one_mul]
    rw [e]
    calc Real.exp (-(m * t * s)) * (Real.exp ((m * t : ℝ) * s) * P)
        ≤ Real.exp (-(m * t * s)) * 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (-(m * t * s)) := mul_one _
  exact h2.trans h4

end FoundationsML.ModelSelection.SPEAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.SPEAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ i, MeasurableSet {x | h i x ≠ c x})
    (w : ℕ → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hws : Summable w) (hw1 : ∑' i, w i ≤ 1)
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (sel : (Fin m → X) → ℕ) (hsel0 : ∀ S, 0 < w (sel S))
    (hopt : ∀ S i, 0 < w i →
      EmpiricalError S c (h (sel S)) + (1 + ε) * Real.log (1 / w (sel S)) / (2 * ε * m) ≤
        EmpiricalError S c (h i) + (1 + ε) * Real.log (1 / w i) / (2 * ε * m))
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ i, 0 < w i → GeneralizationError D c (h (sel S)) ≤
          (1 + ε) ^ 2 * GeneralizationError D c (h i) +
            (1 + ε) * (3 + ε) * Real.log (2 / (w i * δ)) / (2 * ε * m)}).toReal := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set t1 : ℝ := 2 * ε / (1 + ε) ^ 2 with ht1
  have ht10 : 0 < t1 := by positivity
  have hta : Real.exp (-(t1 * (1 + ε))) ≤ 1 - t1 := by
    have h1 := exp_neg_le_quad (t1 * (1 + ε)) (by positivity)
    have e : 1 - t1 * (1 + ε) + (t1 * (1 + ε)) ^ 2 / 2 = 1 - t1 := by
      rw [ht1]; field_simp; ring
    linarith
  have htb : Real.exp ε ≤ 1 + ε * (1 + ε) := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := ε) (by rw [abs_of_pos hε0]; exact hε1)
    have := (abs_le.1 h).2
    nlinarith
  set L : ℕ → ℝ := fun i => Real.log (2 / (w i * δ)) with hL
  set s1 : ℕ → ℝ := fun i => (1 + ε) ^ 2 * L i / (2 * ε * m) with hs1
  set s2 : ℕ → ℝ := fun i => L i / (ε * m) with hs2
  have hes1 : ∀ i, 0 < w i → Real.exp (-(m * t1 * s1 i)) = w i * δ / 2 := by
    intro i hi
    have : (m : ℝ) * t1 * s1 i = L i := by simp only [ht1, hs1]; field_simp
    rw [this, hL, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hes2 : ∀ i, 0 < w i → Real.exp (-(m * ε * s2 i)) = w i * δ / 2 := by
    intro i hi
    have : (m : ℝ) * ε * s2 i = L i := by simp only [hs2]; field_simp
    rw [this, hL, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  set T : ℕ → Set (Fin m → X) := fun i => if 0 < w i then
    {S | s1 i ≤ GeneralizationError D c (h i) - (1 + ε) * EmpiricalError S c (h i)} ∪
    {S | s2 i ≤ EmpiricalError S c (h i) - (1 + ε) * GeneralizationError D c (h i)} else ∅ with hT
  have hTi : ∀ i, μ (T i) ≤ ENNReal.ofReal (w i * δ) := by
    intro i
    by_cases hi : 0 < w i
    · simp only [hT, if_pos hi]
      have h1 := tail_gen D c (h i) (hA i) m hm t1 (1 + ε) ht10 (by linarith) hta (s1 i)
      have h2 := tail_up_gen D c (h i) (hA i) m hm ε (1 + ε) hε0 (by linarith) htb (s2 i)
      rw [hes1 i hi] at h1
      rw [hes2 i hi] at h2
      refine (measure_union_le _ _).trans ?_
      rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ _),
        ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
      apply ENNReal.ofReal_le_ofReal
      linarith
    · simp only [hT, if_neg hi, measure_empty]; exact zero_le
  apply prob_ge_one_sub_of_compl_le μ _ δ hδ0.le
  have hsub : {S : Fin m → X | ∀ i, 0 < w i → GeneralizationError D c (h (sel S)) ≤
      (1 + ε) ^ 2 * GeneralizationError D c (h i) +
        (1 + ε) * (3 + ε) * Real.log (2 / (w i * δ)) / (2 * ε * m)}ᶜ ⊆ ⋃ i, T i := by
    intro S hS
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le] at hS
    obtain ⟨i, hi, hbad⟩ := hS
    by_contra hno
    simp only [Set.mem_iUnion, not_exists] at hno
    have hk := hsel0 S
    have n1 := hno (sel S)
    have n2 := hno i
    simp only [hT, if_pos hk, if_pos hi, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at n1 n2
    have h3 := hopt S i hi
    have hsplit : ∀ j, 0 < w j → L j = Real.log (1 / w j) + Real.log (2 / δ) := by
      intro j hj
      simp only [hL]
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    -- penalized optimality in terms of s1
    have hP : (1 + ε) * EmpiricalError S c (h (sel S)) + s1 (sel S) ≤
        (1 + ε) * EmpiricalError S c (h i) + s1 i := by
      have e1 : s1 (sel S) = (1 + ε) * ((1 + ε) * Real.log (1 / w (sel S)) / (2 * ε * m)) +
          (1 + ε) ^ 2 * Real.log (2 / δ) / (2 * ε * m) := by
        simp only [hs1]; rw [hsplit _ hk]; ring
      have e2 : s1 i = (1 + ε) * ((1 + ε) * Real.log (1 / w i) / (2 * ε * m)) +
          (1 + ε) ^ 2 * Real.log (2 / δ) / (2 * ε * m) := by
        simp only [hs1]; rw [hsplit _ hi]; ring
      rw [e1, e2]
      have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + ε by linarith)
      linarith
    have e3 : (1 + ε) * (3 + ε) * Real.log (2 / (w i * δ)) / (2 * ε * m) = s1 i + (1 + ε) * s2 i := by
      simp only [hs1, hs2, hL]; field_simp; ring
    rw [e3] at hbad
    have h5 : (1 + ε) * EmpiricalError S c (h i) <
        (1 + ε) * ((1 + ε) * GeneralizationError D c (h i) + s2 i) :=
      mul_lt_mul_of_pos_left (by linarith [n2.2]) (by linarith)
    nlinarith [n1.1]
  have hsum : Summable (fun i => w i * δ) := hws.mul_right δ
  calc μ _ ≤ μ (⋃ i, T i) := measure_mono hsub
    _ ≤ ∑' i, μ (T i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal (w i * δ) := ENNReal.tsum_le_tsum hTi
    _ = ENNReal.ofReal (∑' i, w i * δ) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hw0 i) hδ0.le) hsum).symm
    _ ≤ ENNReal.ofReal δ := by
        apply ENNReal.ofReal_le_ofReal
        rw [tsum_mul_right]
        nlinarith
