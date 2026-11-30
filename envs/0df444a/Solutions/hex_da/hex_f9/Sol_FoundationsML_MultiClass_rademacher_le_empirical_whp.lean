-- Prove2me | solution 1 for FoundationsML.MultiClass.rademacher_le_empirical_whp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:00:49.954751+00:00
-- url     : https://prove2.me/submissions/4356837b-ad61-4f4b-9ae0-f3829c87d0e6

import Theorems.hex_33.hex_20.Thm_RadGauss_RiskBound_mcdiarmid_inequality
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

open MeasureTheory FoundationsML.MultiClass

namespace RadEmp

lemma sup_le_sup_add {P : Type*} (Θ : Set P) (hne : Θ.Nonempty) (F G : P → ℝ)
    (hG : BddAbove (G '' Θ)) (c : ℝ) (h : ∀ p ∈ Θ, F p ≤ G p + c) :
    sSup (F '' Θ) ≤ sSup (G '' Θ) + c := by
  apply csSup_le (hne.image _)
  rintro _ ⟨p, hp, rfl⟩
  exact (h p hp).trans (add_le_add_left (le_csSup hG ⟨p, hp, rfl⟩) _)

lemma abs_sup_sub_sup_le {P : Type*} (Θ : Set P) (hne : Θ.Nonempty) (F G : P → ℝ)
    (hF : BddAbove (F '' Θ)) (hG : BddAbove (G '' Θ)) (c : ℝ)
    (h : ∀ p ∈ Θ, |F p - G p| ≤ c) :
    |sSup (F '' Θ) - sSup (G '' Θ)| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · have := sup_le_sup_add Θ hne F G hG c (fun p hp => by
      have := (abs_sub_le_iff.1 (h p hp)).1; linarith)
    linarith
  · have := sup_le_sup_add Θ hne G F hF c (fun p hp => by
      have := (abs_sub_le_iff.1 (h p hp)).2; linarith)
    linarith

lemma abs_avg_le {m : ℕ} (hm : 0 < m) (g : Fin m → ℝ) (c : ℝ) (h : ∀ i, |g i| ≤ c) :
    |(1 / (m : ℝ)) * ∑ i, g i| ≤ c := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / m)]
  have : |∑ i, g i| ≤ m * c := by
    calc |∑ i, g i| ≤ ∑ i, |g i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, c := Finset.sum_le_sum fun i _ => h i
      _ = m * c := by simp
  calc 1 / (m : ℝ) * |∑ i, g i| ≤ 1 / m * (m * c) := by gcongr
    _ = c := by field_simp

lemma int_of_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using h x)

lemma bdd_of_le {P : Type*} (Θ : Set P) (F : P → ℝ) (C : ℝ) (h : ∀ p ∈ Θ, F p ≤ C) :
    BddAbove (F '' Θ) := ⟨C, by rintro _ ⟨p, hp, rfl⟩; exact h p hp⟩


lemma erc_abs_le_one {Z : Type*} {m : ℕ} (hm : 0 < m) (G : Set (Z → ℝ))
    (hGb : ∀ g ∈ G, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) (S : Fin m → Z) :
    |EmpiricalRademacherComplexity G S| ≤ 1 := by
  have hsgn : ∀ (b : Bool) (y : ℝ), |(if b then (1 : ℝ) else -1) * y| = |y| := fun b y => by
    cases b <;> simp
  have hF : ∀ σ : Fin m → Bool, ∀ g ∈ G,
      |(1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)| ≤ 1 := by
    intro σ g hg
    apply abs_avg_le hm
    intro i
    rw [hsgn]
    have := hGb g hg (S i); rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hsup : ∀ σ : Fin m → Bool, |sSup ((fun g : Z → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)| ≤ 1 := by
    intro σ
    rcases G.eq_empty_or_nonempty with hG | ⟨g0, hg0⟩
    · subst hG; simp
    have hbdd := bdd_of_le G (fun g : Z → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) 1
      (fun g hg => (le_abs_self _).trans (hF σ g hg))
    rw [abs_le]; constructor
    · exact le_trans (by linarith [(abs_le.1 (hF σ g0 hg0)).1]) (le_csSup hbdd ⟨g0, hg0, rfl⟩)
    · exact csSup_le ⟨_, g0, hg0, rfl⟩ (by
        rintro _ ⟨g, hg, rfl⟩; exact (le_abs_self _).trans (hF σ g hg))
  unfold EmpiricalRademacherComplexity
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / 2 ^ m)]
  calc 1 / (2 : ℝ) ^ m * |∑ σ : Fin m → Bool, _| ≤ 1 / (2 : ℝ) ^ m * ∑ _σ : Fin m → Bool, (1 : ℝ) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => hsup σ)
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp

lemma erc_bdd_diff {Z : Type*} {m : ℕ} (hm : 0 < m) (G : Set (Z → ℝ))
    (hGb : ∀ g ∈ G, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) (S : Fin m → Z) (i : Fin m) (z : Z) :
    |EmpiricalRademacherComplexity G S - EmpiricalRademacherComplexity G (Function.update S i z)|
      ≤ 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases G.eq_empty_or_nonempty with hG | hGne
  · subst hG; simp [EmpiricalRademacherComplexity]
  have hsgn : ∀ (b : Bool) (y : ℝ), |(if b then (1 : ℝ) else -1) * y| = |y| := fun b y => by
    cases b <;> simp
  have hF : ∀ (T : Fin m → Z) (σ : Fin m → Bool), ∀ g ∈ G,
      (1 / (m : ℝ)) * ∑ j, (if σ j then (1 : ℝ) else -1) * g (T j) ≤ 1 := by
    intro T σ g hg
    refine (le_abs_self _).trans (abs_avg_le hm _ 1 fun j => ?_)
    rw [hsgn]
    have := hGb g hg (T j); rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hσ : ∀ σ : Fin m → Bool,
      |sSup ((fun g : Z → ℝ => (1 / (m : ℝ)) * ∑ j, (if σ j then (1 : ℝ) else -1) * g (S j)) '' G) -
        sSup ((fun g : Z → ℝ => (1 / (m : ℝ)) *
          ∑ j, (if σ j then (1 : ℝ) else -1) * g (Function.update S i z j)) '' G)| ≤ 1 / m := by
    intro σ
    refine abs_sup_sub_sup_le G hGne _ _ (bdd_of_le G _ 1 (hF S σ))
      (bdd_of_le G _ 1 (hF _ σ)) _ fun g hg => ?_
    have hs : ∑ j, (if σ j then (1 : ℝ) else -1) * g (S j) -
        ∑ j, (if σ j then (1 : ℝ) else -1) * g (Function.update S i z j)
        = (if σ i then (1 : ℝ) else -1) * (g (S i) - g z) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [mul_sub]
      · intro j _ hj; simp [Function.update_of_ne hj]
      · simp
    rw [← mul_sub, hs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / m), hsgn]
    have h1 := hGb g hg (S i); have h2 := hGb g hg z
    have : |g (S i) - g z| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc 1 / (m : ℝ) * |g (S i) - g z| ≤ 1 / m * 1 := by gcongr
      _ = 1 / m := mul_one _
  unfold EmpiricalRademacherComplexity
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / 2 ^ m)]
  calc 1 / (2 : ℝ) ^ m * |∑ σ : Fin m → Bool, _| ≤ 1 / (2 : ℝ) ^ m * ∑ _σ : Fin m → Bool, (1 / (m : ℝ)) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => hσ σ)
    _ = 1 / m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp

end RadEmp

open RadEmp in
theorem solution {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (G : Set (Z → ℝ))
    (hGb : ∀ g ∈ G, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) (hm : 0 < m)
    (hR : Measurable (fun S : Fin m → Z => EmpiricalRademacherComplexity G S))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → Z | RademacherComplexity D G m ≤
        EmpiricalRademacherComplexity G S + Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set f : (Fin m → Z) → ℝ := fun S => - EmpiricalRademacherComplexity G S with hf
  have hfm : Measurable f := hR.neg
  have hint : Integrable (fun S : Fin m → Z => EmpiricalRademacherComplexity G S) μ :=
    int_of_bdd μ _ hR 1 (erc_abs_le_one hm G hGb)
  have hfint : ∫ S, f S ∂μ = - RademacherComplexity D G m := by
    rw [hf, integral_neg]; rfl
  set t := Real.sqrt (Real.log (1 / δ) / (2 * m)) with ht
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hδ, hδ1⟩)
  have htpos : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hbd : ∀ (i : Fin m) (S : Fin m → Z) (z : Z), |f S - f (Function.update S i z)| ≤ 1 / m := by
    intro i S z
    have := erc_bdd_diff hm G hGb S i z
    simp only [hf]
    rw [show -EmpiricalRademacherComplexity G S - -EmpiricalRademacherComplexity G (Function.update S i z)
      = -(EmpiricalRademacherComplexity G S - EmpiricalRademacherComplexity G (Function.update S i z)) by ring,
      abs_neg]
    exact this
  have hmc := RadGauss.RiskBound.mcdiarmid_inequality m (fun _ => D) f hfm (fun _ => 1 / (m : ℝ))
    hbd t htpos
  have hexp : Real.exp (-2 * t ^ 2 / ∑ _i : Fin m, (1 / (m : ℝ)) ^ 2) = δ := by
    rw [ht, Real.sq_sqrt (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show -2 * (Real.log (1 / δ) / (2 * m)) / (m * (1 / (m:ℝ)) ^ 2) = - Real.log (1 / δ) by
      field_simp]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  rw [hexp] at hmc
  set Gd := {S : Fin m → Z | RademacherComplexity D G m ≤
        EmpiricalRademacherComplexity G S + t} with hGd
  have hGm : MeasurableSet Gd := measurableSet_le measurable_const (hR.add measurable_const)
  have hGc : Gdᶜ ⊆ {x | t ≤ f x - ∫ y, f y ∂μ} := by
    intro S hS
    simp only [hGd, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hS
    simp only [Set.mem_setOf_eq, hfint, hf]; linarith
  have h1' : μ Gdᶜ ≤ ENNReal.ofReal δ := (measure_mono hGc).trans hmc
  have hsum : μ Gd + μ Gdᶜ = 1 := by rw [measure_add_measure_compl hGm, measure_univ]
  have hreal : (μ Gd).toReal + (μ Gdᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum]; simp
  have : (μ Gdᶜ).toReal ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ.le h1'
  show 1 - δ ≤ (μ Gd).toReal
  linarith
