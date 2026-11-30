-- Prove2me | solution 1 for FoundationsRL.TailBounds.lemma_36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:47:37.82128+00:00
-- url     : https://prove2.me/submissions/9523d90f-1cfc-4cc5-b060-077d7a9df52e

import Mathlib
import Theorems.hex_b5.hex_33.Thm_FoundationsRL_TailBounds_lemma_35
open MeasureTheory ProbabilityTheory

namespace M36

/-- Union bound for two measurable events with an a.e. inclusion. -/
lemma union_bound {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B S : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B) (δ : ℝ)
    (hPA : 1 - δ / 2 ≤ μ.real A) (hPB : 1 - δ / 2 ≤ μ.real B)
    (hsub : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B → ω ∈ S) : 1 - δ ≤ μ.real S := by
  have h1 : μ.real (A ∪ B) + μ.real (A ∩ B) = μ.real A + μ.real B :=
    measureReal_union_add_inter hB
  have h2 : μ.real (A ∪ B) ≤ 1 := measureReal_le_one
  have h3 : μ (A ∩ B) ≤ μ S := by
    apply measure_mono_ae
    filter_upwards [hsub] with ω hω h
    exact hω h.1 h.2
  have h4 : μ.real (A ∩ B) ≤ μ.real S :=
    ENNReal.toReal_mono (measure_ne_top _ _) h3
  linarith

end M36

open M36 in
theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (T : ℕ) (X : ℕ → Ω → ℝ)
    (hX : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (X t))
    (R : ℝ) (hR : 0 ≤ R) (hbdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, 0 ≤ X t ω ∧ X t ω ≤ R)
    (δ : ℝ) (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω |
        ∑ t ∈ Finset.Icc 1 T, X t ω ≤
            3 / 2 * ∑ t ∈ Finset.Icc 1 T, (μ[X t | ℱ (t - 1)]) ω + 4 * R * Real.log (2 * δ⁻¹) ∧
        ∑ t ∈ Finset.Icc 1 T, (μ[X t | ℱ (t - 1)]) ω ≤
            2 * ∑ t ∈ Finset.Icc 1 T, X t ω + 8 * R * Real.log (2 * δ⁻¹)} := by
  set S := {ω |
        ∑ t ∈ Finset.Icc 1 T, X t ω ≤
            3 / 2 * ∑ t ∈ Finset.Icc 1 T, (μ[X t | ℱ (t - 1)]) ω + 4 * R * Real.log (2 * δ⁻¹) ∧
        ∑ t ∈ Finset.Icc 1 T, (μ[X t | ℱ (t - 1)]) ω ≤
            2 * ∑ t ∈ Finset.Icc 1 T, X t ω + 8 * R * Real.log (2 * δ⁻¹)} with hS
  -- trivial case δ ≥ 1
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · have : 0 ≤ μ.real S := measureReal_nonneg
    linarith
  -- notation
  set E : ℕ → Ω → ℝ := fun t => μ[X t | ℱ (t - 1)] with hE
  have hL : 0 < Real.log (2 * δ⁻¹) := by
    apply Real.log_pos
    have : 1 < δ⁻¹ := (one_lt_inv₀ hδ).2 hδ1
    linarith
  -- basic facts
  have hXm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[m] (X t) := fun t ht =>
    (hX t ht).mono (ℱ.le t)
  have hXint : ∀ t ∈ Finset.Icc 1 T, Integrable (X t) μ := by
    intro t ht
    refine Integrable.of_bound (hXm t ht).aestronglyMeasurable R ?_
    filter_upwards [hbdd t ht] with ω hω
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hω.1, hω.2]
  have hEm : ∀ t, StronglyMeasurable[ℱ (t - 1)] (E t) := fun t => stronglyMeasurable_condExp
  have hEmt : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (E t) := fun t _ =>
    (hEm t).mono (ℱ.mono (Nat.sub_le t 1))
  have hEmm : ∀ t, StronglyMeasurable[m] (E t) := fun t => (hEm t).mono (ℱ.le _)
  have hEbd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, 0 ≤ E t ω ∧ E t ω ≤ R := by
    intro t ht
    have h0 : 0 ≤ᵐ[μ] E t := condExp_nonneg (by
      filter_upwards [hbdd t ht] with ω hω; exact hω.1)
    have h1 : E t ≤ᵐ[μ] μ[fun _ => R | ℱ (t - 1)] :=
      condExp_mono (hXint t ht) (integrable_const R) (by
        filter_upwards [hbdd t ht] with ω hω; exact hω.2)
    rw [condExp_const (ℱ.le _) R] at h1
    filter_upwards [h0, h1] with ω a b
    exact ⟨a, b⟩
  have hEint : ∀ t, Integrable (E t) μ := fun t => integrable_condExp
  -- R = 0 case
  rcases eq_or_lt_of_le hR with hR0 | hRpos
  · subst hR0
    have hX0 : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, X t ω = 0 := fun t ht => by
      filter_upwards [hbdd t ht] with ω hω; linarith [hω.1, hω.2]
    have hE0 : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, E t ω = 0 := fun t ht => by
      filter_upwards [hEbd t ht] with ω hω; linarith [hω.1, hω.2]
    have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.Icc 1 T, X t ω = 0 ∧ E t ω = 0 := by
      rw [Finset.eventually_all]
      intro t ht
      filter_upwards [hX0 t ht, hE0 t ht] with ω a b using ⟨a, b⟩
    have : μ Set.univ ≤ μ S := by
      apply measure_mono_ae
      filter_upwards [hall] with ω hω _
      have s1 : ∑ t ∈ Finset.Icc 1 T, X t ω = 0 :=
        Finset.sum_eq_zero fun t ht => (hω t ht).1
      have s2 : ∑ t ∈ Finset.Icc 1 T, E t ω = 0 :=
        Finset.sum_eq_zero fun t ht => (hω t ht).2
      show ∑ t ∈ Finset.Icc 1 T, X t ω ≤ 3 / 2 * ∑ t ∈ Finset.Icc 1 T, E t ω + 4 * 0 * Real.log (2 * δ⁻¹) ∧
        ∑ t ∈ Finset.Icc 1 T, E t ω ≤ 2 * ∑ t ∈ Finset.Icc 1 T, X t ω + 8 * 0 * Real.log (2 * δ⁻¹)
      rw [s1, s2]
      constructor <;> simp
    have : μ.real S = 1 := by
      have hle : μ S ≤ 1 := prob_le_one
      have : μ S = 1 := le_antisymm hle (by simpa using this)
      simp [Measure.real, this]
    linarith
  -- main case R > 0
  set Y : ℕ → Ω → ℝ := fun t ω => X t ω - E t ω with hY
  have hYm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (Y t) := fun t ht =>
    (hX t ht).sub (hEmt t ht)
  have hYint : ∀ t ∈ Finset.Icc 1 T, Integrable (Y t) μ := fun t ht =>
    (hXint t ht).sub (hEint t)
  have hYmds : ∀ t ∈ Finset.Icc 1 T, μ[Y t | ℱ (t - 1)] =ᵐ[μ] 0 := by
    intro t ht
    have h := condExp_sub (m := ℱ (t - 1)) (hXint t ht) (hEint t)
    have h2 : μ[E t | ℱ (t - 1)] = E t := condExp_of_stronglyMeasurable (ℱ.le _) (hEm t) (hEint t)
    have hYeq : Y t = X t - E t := rfl
    rw [hYeq]
    filter_upwards [h] with ω hω
    rw [hω, Pi.sub_apply, h2]
    simp [hE]
  have hYbd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, |Y t ω| ≤ R := by
    intro t ht
    filter_upwards [hbdd t ht, hEbd t ht] with ω a b
    simp only [hY, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  -- conditional variance bound: μ[Y²|F] ≤ R * E a.e.
  have hvar : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
      (μ[fun ω' => Y t ω' ^ 2 | ℱ (t - 1)]) ω ≤ R * E t ω := by
    intro t ht
    -- pointwise: Y² ≤ R X - 2 E X + E² a.e.
    have hXX : Integrable (fun ω => X t ω * X t ω) μ := by
      refine Integrable.of_bound ((hXm t ht).mul (hXm t ht)).aestronglyMeasurable (R * R) ?_
      filter_upwards [hbdd t ht] with ω hω
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by rw [abs_of_nonneg hω.1]; exact hω.2)
        (by rw [abs_of_nonneg hω.1]; exact hω.2) (abs_nonneg _) hR
    have hEX : Integrable (E t * X t) μ := by
      refine Integrable.of_bound ((hEmm t).mul (hXm t ht)).aestronglyMeasurable (R * R) ?_
      filter_upwards [hbdd t ht, hEbd t ht] with ω hω hω'
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by rw [abs_of_nonneg hω'.1]; exact hω'.2)
        (by rw [abs_of_nonneg hω.1]; exact hω.2) (abs_nonneg _) hR
    have hEE : Integrable (fun ω => E t ω * E t ω) μ := by
      refine Integrable.of_bound ((hEmm t).mul (hEmm t)).aestronglyMeasurable (R * R) ?_
      filter_upwards [hEbd t ht] with ω hω
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by rw [abs_of_nonneg hω.1]; exact hω.2)
        (by rw [abs_of_nonneg hω.1]; exact hω.2) (abs_nonneg _) hR
    set G : Ω → ℝ := fun ω => R * X t ω - 2 * (E t * X t) ω + E t ω * E t ω with hG
    have hGint : Integrable G μ :=
      (((hXint t ht).const_mul R).sub (hEX.const_mul 2)).add hEE
    have hY2int : Integrable (fun ω' => Y t ω' ^ 2) μ := by
      have : (fun ω' => Y t ω' ^ 2) = fun ω => X t ω * X t ω - 2 * (E t * X t) ω + E t ω * E t ω := by
        funext ω; simp only [hY, Pi.mul_apply]; ring
      rw [this]; exact (hXX.sub (hEX.const_mul 2)).add hEE
    have hle : (fun ω' => Y t ω' ^ 2) ≤ᵐ[μ] G := by
      filter_upwards [hbdd t ht] with ω hω
      simp only [hY, hG, Pi.mul_apply]
      nlinarith [hω.1, hω.2]
    have hmono := condExp_mono (m := ℱ (t - 1)) hY2int hGint hle
    -- compute μ[G|F]
    have hc1 : μ[fun ω => R * X t ω | ℱ (t - 1)] =ᵐ[μ] fun ω => R * E t ω := by
      have := condExp_smul (μ := μ) R (X t) (ℱ (t - 1))
      have hfx : (fun ω => R * X t ω) = R • X t := by funext ω; simp [smul_eq_mul]
      rw [hfx]
      filter_upwards [this] with ω hω
      rw [hω]; rfl
    have hc2 : μ[E t * X t | ℱ (t - 1)] =ᵐ[μ] E t * E t :=
      condExp_mul_of_stronglyMeasurable_left (hEm t) hEX (hXint t ht)
    have hc2' : μ[fun ω => 2 * (E t * X t) ω | ℱ (t - 1)] =ᵐ[μ] fun ω => 2 * (E t ω * E t ω) := by
      have := condExp_smul (μ := μ) (2 : ℝ) (E t * X t) (ℱ (t - 1))
      filter_upwards [this, hc2] with ω hω hω2
      have : (fun ω => 2 * (E t * X t) ω) = (2 : ℝ) • (E t * X t) := by
        funext ω; simp [smul_eq_mul]
      rw [this, hω, Pi.smul_apply, hω2, smul_eq_mul, Pi.mul_apply]
    have hc3 : μ[fun ω => E t ω * E t ω | ℱ (t - 1)] = fun ω => E t ω * E t ω :=
      condExp_of_stronglyMeasurable (ℱ.le _) ((hEm t).mul (hEm t)) hEE
    have hsplit1 := condExp_sub (m := ℱ (t - 1)) ((hXint t ht).const_mul R) (hEX.const_mul 2)
    have hsplit2 := condExp_add (m := ℱ (t - 1))
      (((hXint t ht).const_mul R).sub (hEX.const_mul 2)) hEE
    have hGeq : G = (fun ω => R * X t ω) - (fun ω => 2 * (E t * X t) ω) +
        (fun ω => E t ω * E t ω) := by
      funext ω; simp [hG]
    filter_upwards [hmono, hsplit1, hsplit2, hc1, hc2', hEbd t ht] with ω h1 h2 h3 h4 h5 h6
    rw [hGeq] at h1
    rw [h3, Pi.add_apply, h2, Pi.sub_apply, h4, h5, hc3] at h1
    nlinarith [h6.1, h6.2]
  -- apply lemma 35 to Y and -Y
  set η : ℝ := 1 / (2 * R) with hη
  have hη0 : 0 < η := by positivity
  have hηR : η < 1 / R := by
    rw [hη]; exact one_div_lt_one_div_of_lt hRpos (by linarith)
  have hδ2 : 0 < δ / 2 := by positivity
  have hlog : Real.log (δ / 2)⁻¹ = Real.log (2 * δ⁻¹) := by
    congr 1; field_simp
  have h35a := FoundationsRL.TailBounds.lemma_35 μ ℱ T Y hYm hYmds R hYbd η hη0 hηR (δ / 2) hδ2
  set Z : ℕ → Ω → ℝ := fun t ω => -Y t ω with hZ
  have hZm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (Z t) := fun t ht => (hYm t ht).neg
  have hZmds : ∀ t ∈ Finset.Icc 1 T, μ[Z t | ℱ (t - 1)] =ᵐ[μ] 0 := by
    intro t ht
    have h := condExp_neg (μ := μ) (Y t) (ℱ (t - 1))
    have hZeq : Z t = -Y t := rfl
    rw [hZeq]
    filter_upwards [h, hYmds t ht] with ω a b
    rw [a, Pi.neg_apply, b]; simp
  have hZbd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, |Z t ω| ≤ R := fun t ht => by
    filter_upwards [hYbd t ht] with ω h; simpa [hZ] using h
  have h35b := FoundationsRL.TailBounds.lemma_35 μ ℱ T Z hZm hZmds R hZbd η hη0 hηR (δ / 2) hδ2
  have hZ2 : ∀ t, (fun ω' => Z t ω' ^ 2) = fun ω' => Y t ω' ^ 2 := fun t => by
    funext ω; simp [hZ]
  simp only [hZ2] at h35b
  -- measurability of the events
  have hmeasEvent : ∀ W : ℕ → Ω → ℝ, (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[m] (W t)) →
      MeasurableSet {ω | ∀ T' ≤ T, ∑ t ∈ Finset.Icc 1 T', W t ω ≤
        η * ∑ t ∈ Finset.Icc 1 T', (μ[fun ω' => Y t ω' ^ 2 | ℱ (t - 1)]) ω
          + Real.log (δ / 2)⁻¹ / η} := by
    intro W hW
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun T' => MeasurableSet.iInter fun hT' => ?_
    refine measurableSet_le ?_ ?_
    · refine Finset.measurable_sum _ fun t ht => (hW t ?_).measurable
      simp only [Finset.mem_Icc] at ht ⊢; omega
    · refine Measurable.add (Measurable.const_mul ?_ _) measurable_const
      exact Finset.measurable_sum _ fun t _ =>
        (stronglyMeasurable_condExp.mono (ℱ.le _)).measurable
  have hA := hmeasEvent Y fun t ht => (hYm t ht).mono (ℱ.le t)
  have hB := hmeasEvent Z fun t ht => (hZm t ht).mono (ℱ.le t)
  have hδhalf : 1 - δ / 2 = 1 - (δ / 2) := rfl
  refine union_bound μ _ _ S hA hB δ h35a h35b ?_
  -- a.e. inclusion
  have hgood : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.Icc 1 T,
      (μ[fun ω' => Y t ω' ^ 2 | ℱ (t - 1)]) ω ≤ R * E t ω := by
    rw [Finset.eventually_all]; exact hvar
  filter_upwards [hgood] with ω hg hAω hBω
  have a := hAω T le_rfl
  have b := hBω T le_rfl
  have hV : ∑ t ∈ Finset.Icc 1 T, (μ[fun ω' => Y t ω' ^ 2 | ℱ (t - 1)]) ω ≤
      R * ∑ t ∈ Finset.Icc 1 T, E t ω := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hg
  have hsumY : ∑ t ∈ Finset.Icc 1 T, Y t ω =
      ∑ t ∈ Finset.Icc 1 T, X t ω - ∑ t ∈ Finset.Icc 1 T, E t ω := by
    rw [← Finset.sum_sub_distrib]
  have hsumZ : ∑ t ∈ Finset.Icc 1 T, Z t ω =
      ∑ t ∈ Finset.Icc 1 T, E t ω - ∑ t ∈ Finset.Icc 1 T, X t ω := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => ?_
    simp [hZ, hY]
  rw [hsumY, hlog] at a
  rw [hsumZ, hlog] at b
  have hηV : η * ∑ t ∈ Finset.Icc 1 T, (μ[fun ω' => Y t ω' ^ 2 | ℱ (t - 1)]) ω ≤
      (1 / 2) * ∑ t ∈ Finset.Icc 1 T, E t ω := by
    calc _ ≤ η * (R * ∑ t ∈ Finset.Icc 1 T, E t ω) := mul_le_mul_of_nonneg_left hV hη0.le
      _ = _ := by rw [hη]; field_simp
  have hLη : Real.log (2 * δ⁻¹) / η = 2 * R * Real.log (2 * δ⁻¹) := by
    rw [hη]; field_simp
  rw [hLη] at a b
  have hRL : 0 ≤ R * Real.log (2 * δ⁻¹) := by positivity
  show _ ∧ _
  constructor
  · show ∑ t ∈ Finset.Icc 1 T, X t ω ≤ 3 / 2 * ∑ t ∈ Finset.Icc 1 T, E t ω + 4 * R * Real.log (2 * δ⁻¹)
    nlinarith
  · show ∑ t ∈ Finset.Icc 1 T, E t ω ≤ 2 * ∑ t ∈ Finset.Icc 1 T, X t ω + 8 * R * Real.log (2 * δ⁻¹)
    nlinarith
