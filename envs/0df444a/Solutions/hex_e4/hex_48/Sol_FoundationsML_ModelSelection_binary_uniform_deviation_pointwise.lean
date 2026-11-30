-- Prove2me | solution 1 for FoundationsML.ModelSelection.binary_uniform_deviation_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:05:17.621313+00:00
-- url     : https://prove2.me/submissions/6fbc66dc-649c-4ffb-ad25-92216f9f1eff

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Theorems.hex_44.hex_fe.Thm_FoundationsML_MultiClass_slot_symmetrization_bound_pointwise

open MeasureTheory

namespace FoundationsML.ModelSelection.UDAux

/-- sign of a Boolean. -/
private lemma sum_sign_eq_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have hinv : Function.Involutive (fun σ : Fin m → Bool => fun j => !σ j) := by
    intro σ; funext j; simp
  have h := Fintype.sum_equiv (hinv.toPerm _) (fun σ : Fin m → Bool => (if σ i then (1 : ℝ) else -1))
    (fun σ => -(if σ i then (1 : ℝ) else -1)) (by
      intro σ; simp only [Function.Involutive.coe_toPerm]
      rcases Bool.eq_false_or_eq_true (σ i) with h | h <;> simp [h])
  rw [Finset.sum_neg_distrib] at h
  linarith

lemma affine_csSup (s : Set ℝ) (hs : s.Nonempty) (hb : BddAbove s) (a b : ℝ) (hb0 : 0 ≤ b) :
    sSup ((fun y => a + b * y) '' s) = a + b * sSup s := by
  symm
  exact Monotone.map_csSup_of_continuousAt (f := fun y => a + b * y)
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt)
    (fun x y hxy => by dsimp only; nlinarith) hs hb

end FoundationsML.ModelSelection.UDAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.UDAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h)
    (H0 : Set (X → ℝ)) (hH0c : H0.Countable) (hH0s : H0 ⊆ H)
    (hH0d : ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
      ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    MeasurableSet {S : Fin m → X | ∀ h ∈ H, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))} ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ h ∈ H,
        GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  classical
  -- loss
  set ℓ : (X → ℝ) → Fin m ⊕ Fin m → X → ℝ := fun p _ x =>
    if p ∈ H then (if p x ≠ c x then (1 : ℝ) else 0) else 0 with hℓdef
  set e : (X → ℝ) → ℝ := fun p => GeneralizationError D c p with hedef
  have hmeasset : ∀ p ∈ H, MeasurableSet {x | p x ≠ c x} := fun p hp =>
    (measurableSet_eq_fun (hH_meas p hp) hc_meas).compl
  have hℓind : ∀ p ∈ H, ∀ s, ℓ p s = Set.indicator {x | p x ≠ c x} 1 := by
    intro p hp s; funext x
    simp only [hℓdef, hp, if_true, Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  have hint : ∀ p ∈ H, ∀ s, ∫ x, ℓ p s x ∂D = e p := by
    intro p hp s
    rw [hℓind p hp s, integral_indicator_one (hmeasset p hp)]
    rfl
  have hℓb : ∀ p s x, ℓ p s x ∈ Set.Icc (0 : ℝ) 1 := by
    intro p s x; simp only [hℓdef]; split_ifs <;> norm_num
  have hℓm : ∀ p s, Measurable (ℓ p s) := by
    intro p s
    by_cases hp : p ∈ H
    · rw [hℓind p hp s]; exact measurable_one.indicator (hmeasset p hp)
    · have : ℓ p s = fun _ => 0 := by funext x; simp [hℓdef, hp]
      rw [this]; exact measurable_const
  have h1 : ∀ p ∈ H, ∃ q ∈ H, (∀ i, ℓ q (Sum.inl i) = ℓ p (Sum.inl i)) ∧
      ∀ i, e p ≤ ∫ x, ℓ q (Sum.inr i) x ∂D := by
    intro p hp; exact ⟨p, hp, fun _ => rfl, fun i => (hint p hp (Sum.inr i)).ge⟩
  have h2 : ∀ τ : Fin m → Bool, ∀ p ∈ H, ∃ q ∈ H, ∀ i,
      ℓ q (Sum.inl i) = ℓ p (if τ i then Sum.inl i else Sum.inr i) ∧
      ℓ q (Sum.inr i) = ℓ p (if τ i then Sum.inr i else Sum.inl i) := by
    intro τ p hp; exact ⟨p, hp, fun i => ⟨rfl, rfl⟩⟩
  -- pointwise approximation
  have h3 : ∀ p ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
      (∀ s x, Filter.Tendsto (fun n => ℓ (q n) s x) Filter.atTop (nhds (ℓ p s x))) ∧
      Filter.Tendsto (fun n => e (q n)) Filter.atTop (nhds (e p)) := by
    intro p hp
    obtain ⟨q, hq0, hqt⟩ := hH0d p hp
    have hqH : ∀ n, q n ∈ H := fun n => hH0s (hq0 n)
    have hev : ∀ x, ∀ᶠ n in Filter.atTop, q n x = p x := by
      intro x
      have := (Metric.tendsto_nhds.1 (hqt x)) 1 one_pos
      filter_upwards [this] with n hn
      rw [Real.dist_eq] at hn
      rcases hH (q n) (hqH n) x with h | h <;> rcases hH p hp x with h' | h' <;>
        rw [h, h'] at hn <;> rw [h, h'] <;> norm_num at hn
    have hlt : ∀ s x, Filter.Tendsto (fun n => ℓ (q n) s x) Filter.atTop (nhds (ℓ p s x)) := by
      intro s x
      apply tendsto_const_nhds.congr'
      filter_upwards [hev x] with n hn
      simp only [hℓdef, hqH n, hp, if_true, hn]
    refine ⟨q, hq0, hlt, ?_⟩
    have hconv : Filter.Tendsto (fun n => ∫ x, ℓ (q n) (Sum.inl ⟨0, hm⟩) x ∂D) Filter.atTop
        (nhds (∫ x, ℓ p (Sum.inl ⟨0, hm⟩) x ∂D)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      · intro n; exact (hℓm (q n) (Sum.inl ⟨0, hm⟩)).aestronglyMeasurable
      · exact integrable_const _
      · intro n; exact Filter.Eventually.of_forall (fun x => by
          have := hℓb (q n) (Sum.inl ⟨0, hm⟩) x
          rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
      · exact Filter.Eventually.of_forall (fun x => hlt (Sum.inl ⟨0, hm⟩) x)
    have e1 : (fun n => e (q n)) = fun n => ∫ x, ℓ (q n) (Sum.inl ⟨0, hm⟩) x ∂D := by
      funext n; rw [hint _ (hqH n) (Sum.inl ⟨0, hm⟩)]
    rw [e1, ← hint p hp (Sum.inl ⟨0, hm⟩)]
    exact hconv
  -- Rademacher identity
  have hR : ∀ (s : Fin m ⊕ Fin m → Fin m ⊕ Fin m) (S : Fin m → X),
      (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
        sSup ((fun p => (1 / (m : ℝ)) *
          ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (s (Sum.inl i)) (S i)) '' H) =
      (1 / 2) * EmpiricalRademacherComplexity H S := by
    intro s S
    unfold EmpiricalRademacherComplexity
    -- τ involution
    let τ : (Fin m → Bool) → (Fin m → Bool) := fun σ i => if c (S i) = 1 then !σ i else σ i
    have hτ : Function.Involutive τ := by
      intro σ; funext i; simp only [τ]; split_ifs <;> simp
    let g : (Fin m → Bool) → (X → ℝ) → ℝ := fun σ p =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * p (S i)
    have hbdd : ∀ σ, BddAbove (g σ '' H) := by
      intro σ
      refine ⟨∑ i : Fin m, (1 / (m : ℝ)), ?_⟩
      rintro y ⟨p, hp, rfl⟩
      simp only [g, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      rcases hH p hp (S i) with h | h <;> split_ifs <;> rw [h] <;>
        · have : 0 < 1 / (m : ℝ) := by positivity
          nlinarith
    have hne : ∀ σ, (g σ '' H).Nonempty := fun σ => hHne.image _
    have key : ∀ σ : Fin m → Bool,
        sSup ((fun p => (1 / (m : ℝ)) *
          ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (s (Sum.inl i)) (S i)) '' H) =
        (1 / (2 * m)) * ∑ i, (if σ i then (1 : ℝ) else -1) + (1 / 2) * sSup (g (τ σ) '' H) := by
      intro σ
      rw [← affine_csSup _ (hne (τ σ)) (hbdd (τ σ)) _ _ (by norm_num), Set.image_image]
      apply congrArg
      apply Set.image_congr
      intro p hp
      simp only [g, τ, hℓdef, hp, if_true]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rcases hH p hp (S i) with h | h <;> rcases hc (S i) with h' | h' <;>
        rcases Bool.eq_false_or_eq_true (σ i) with hσ | hσ <;> simp [h, h', hσ] <;> norm_num <;> ring
    simp_rw [key]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]
    simp only [sum_sign_eq_zero, Finset.sum_const_zero, mul_zero, zero_add]
    have hsw : ∑ σ : Fin m → Bool, sSup (g (τ σ) '' H) = ∑ σ : Fin m → Bool, sSup (g σ '' H) :=
      Fintype.sum_equiv (hτ.toPerm _) _ _ (fun σ => rfl)
    rw [hsw]; simp only [g]; ring
  have hB : ∀ (s : Fin m ⊕ Fin m → Fin m ⊕ Fin m),
      ∫ S, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
        sSup ((fun p => (1 / (m : ℝ)) *
          ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (s (Sum.inl i)) (S i)) '' H)
        ∂(Measure.pi (fun _ : Fin m => D)) ≤ RademacherComplexity D H m / 2 := by
    intro s
    simp_rw [hR s]
    rw [integral_const_mul]; unfold RademacherComplexity; linarith
  obtain ⟨hmeas, hprob⟩ := FoundationsML.MultiClass.slot_symmetrization_bound_pointwise D m hm H hHne
    ℓ e hℓb hℓm h1 h2 H0 hH0c hH0s h3 (RademacherComplexity D H m / 2) (hB id) (hB id)
    δ hδ hδ1
  -- identify the sets
  have hEmp : ∀ (S : Fin m → X) (p : X → ℝ), p ∈ H →
      (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i) = EmpiricalError S c p := by
    intro S p hp
    unfold EmpiricalError
    simp only [hℓdef, hp, if_true]
    rw [Finset.sum_boole]; ring
  have hset : {S : Fin m → X | sSup ((fun p => e p - (1 / (m : ℝ)) *
      ∑ i, ℓ p (Sum.inl i) (S i)) '' H) ≤ 2 * (RademacherComplexity D H m / 2) +
        Real.sqrt (Real.log (1 / δ) / (2 * m))} =
      {S : Fin m → X | ∀ h ∈ H, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))} := by
    ext S
    simp only [Set.mem_setOf_eq]
    have hbd : BddAbove ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' H) := by
      refine ⟨1, ?_⟩
      rintro y ⟨p, hp, rfl⟩
      have h0 : 0 ≤ (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i) := by
        apply mul_nonneg (by positivity)
        exact Finset.sum_nonneg (fun i _ => (hℓb p (Sum.inl i) (S i)).1)
      have h1' : e p ≤ 1 := by
        simp only [hedef, GeneralizationError]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      linarith
    rw [csSup_le_iff hbd (hHne.image _)]
    constructor
    · intro hS h hh
      have := hS _ ⟨h, hh, rfl⟩
      simp only at this
      rw [hEmp S h hh] at this
      simp only [hedef] at this
      linarith
    · rintro hS y ⟨p, hp, rfl⟩
      simp only
      rw [hEmp S p hp]
      have := hS p hp
      simp only [hedef]
      linarith
  rw [hset] at hprob
  refine ⟨?_, hprob⟩
  rw [← hset]
  exact measurableSet_le hmeas measurable_const
