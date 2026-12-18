-- Prove2me | solution 1 for PriorAgnosticAgg.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:02:35.060061+00:00
-- url     : https://prove2.me/submissions/25b64538-1eb0-44ff-b41b-98d8a22512dc

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u
namespace PriorAgnosticAgg
open MeasureTheory

namespace Instance
variable (I : Instance.{u})

lemma theta_mem (p : Bool × I.S₁ × I.S₂) : I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h0, h12, h1⟩ := I.hθ
  unfold theta stateVal; split_ifs <;> constructor <;> linarith

lemma measurable_theta : Measurable I.theta := by
  unfold theta stateVal
  exact (Measurable.of_discrete (f := fun b : Bool => if b then I.θ₂ else I.θ₁)).comp measurable_fst

lemma integrable_theta : Integrable I.theta I.law :=
  Integrable.of_bound I.measurable_theta.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      have := I.theta_mem p; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])

lemma sigma₁_le : I.sigma₁ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_fst.comp measurable_snd).comap_le
lemma sigma₂_le : I.sigma₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_snd.comp measurable_snd).comap_le
lemma sigma₁₂_le : I.sigma₁₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  measurable_snd.comap_le
lemma sigma₁_le_sigma₁₂ : I.sigma₁ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.1) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le
lemma sigma₂_le_sigma₁₂ : I.sigma₂ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.2) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_snd.comap_le

/-- conditional expectations of `θ` lie in `[0,1]` a.e. -/
lemma condExp_theta_mem (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    ∀ᵐ p ∂I.law, condExp m I.law I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law I.theta :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (I.theta_mem p).1)
  have h1 : condExp m I.law I.theta ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono I.integrable_theta (integrable_const _)
      (Filter.Eventually.of_forall fun p => (I.theta_mem p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩

end Instance

lemma outcomeLoss_sub (y b t : ℝ) :
    outcomeLoss y t - outcomeLoss b t = (y - b) ^ 2 + 2 * ((y - b) * (b - t)) := by
  unfold outcomeLoss; ring

theorem lemma_2_1' (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (I : Instance.{u}) :
    regret f I = ∫ p, (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2 ∂I.law := by
  set Y : Bool × I.S₁ × I.S₂ → ℝ := fun p => f (I.report₁ p) (I.report₂ p) with hY
  have hr1 : ∀ᵐ p ∂I.law, I.report₁ p ∈ Set.Icc (0:ℝ) 1 := I.condExp_theta_mem I.sigma₁ I.sigma₁_le
  have hr2 : ∀ᵐ p ∂I.law, I.report₂ p ∈ Set.Icc (0:ℝ) 1 := I.condExp_theta_mem I.sigma₂ I.sigma₂_le
  have hB : ∀ᵐ p ∂I.law, I.bayes p ∈ Set.Icc (0:ℝ) 1 := I.condExp_theta_mem I.sigma₁₂ I.sigma₁₂_le
  -- measurability w.r.t. σ(s₁,s₂)
  have hr1m : StronglyMeasurable[I.sigma₁₂] I.report₁ :=
    (stronglyMeasurable_condExp (m := I.sigma₁) (μ := I.law) (f := I.theta)).mono I.sigma₁_le_sigma₁₂
  have hr2m : StronglyMeasurable[I.sigma₁₂] I.report₂ :=
    (stronglyMeasurable_condExp (m := I.sigma₂) (μ := I.law) (f := I.theta)).mono I.sigma₂_le_sigma₁₂
  have hBm : StronglyMeasurable[I.sigma₁₂] I.bayes := stronglyMeasurable_condExp
  have hYm : StronglyMeasurable[I.sigma₁₂] Y :=
    (hfm.comp (hr1m.measurable.prodMk hr2m.measurable)).stronglyMeasurable
  have hDm : StronglyMeasurable[I.sigma₁₂] (fun p => Y p - I.bayes p) := hYm.sub hBm
  have hYb : ∀ᵐ p ∂I.law, Y p ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hr1, hr2] with p h1 h2 using hf _ h1 _ h2
  -- integrability
  have bnd : ∀ {g : Bool × I.S₁ × I.S₂ → ℝ}, StronglyMeasurable[I.sigma₁₂] g →
      ∀ C : ℝ, (∀ᵐ p ∂I.law, ‖g p‖ ≤ C) → Integrable g I.law := fun hg C hC =>
    Integrable.of_bound (hg.mono I.sigma₁₂_le).aestronglyMeasurable C hC
  have hDint : Integrable (fun p => Y p - I.bayes p) I.law := bnd hDm 1 (by
    filter_upwards [hYb, hB] with p h1 h2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  have hθint := I.integrable_theta
  have hDθ : Integrable ((fun p => Y p - I.bayes p) * I.theta) I.law := by
    refine Integrable.of_bound ((hDm.mono I.sigma₁₂_le).aestronglyMeasurable.mul
      I.measurable_theta.aestronglyMeasurable) 1 ?_
    filter_upwards [hYb, hB] with p h1 h2
    have h3 := I.theta_mem p
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    have : |Y p - I.bayes p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have : |I.theta p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
    nlinarith [abs_nonneg (Y p - I.bayes p), abs_nonneg (I.theta p)]
  -- the cross term vanishes
  have hcross : ∫ p, (Y p - I.bayes p) * (I.bayes p - I.theta p) ∂I.law = 0 := by
    have e : condExp I.sigma₁₂ I.law ((fun p => Y p - I.bayes p) * I.theta)
        =ᵐ[I.law] (fun p => Y p - I.bayes p) * I.bayes :=
      condExp_mul_of_aestronglyMeasurable_left hDm.aestronglyMeasurable hDθ hθint
    have i1 := integral_condExp (m := I.sigma₁₂) (μ := I.law)
      (f := (fun p => Y p - I.bayes p) * I.theta) I.sigma₁₂_le
    rw [integral_congr_ae e] at i1
    have hDB : Integrable ((fun p => Y p - I.bayes p) * I.bayes) I.law := by
      refine Integrable.of_bound ((hDm.mono I.sigma₁₂_le).aestronglyMeasurable.mul
        (hBm.mono I.sigma₁₂_le).aestronglyMeasurable) 1 ?_
      filter_upwards [hYb, hB] with p h1 h2
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      have : |Y p - I.bayes p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have : |I.bayes p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
      nlinarith [abs_nonneg (Y p - I.bayes p), abs_nonneg (I.bayes p)]
    simp only [mul_sub]
    have := integral_sub hDB hDθ
    simp only [Pi.mul_apply] at this i1
    rw [this, i1, sub_self]
  unfold regret
  simp_rw [outcomeLoss_sub]
  have hsq : Integrable (fun p => (Y p - I.bayes p) ^ 2) I.law := by
    refine Integrable.of_bound ((hDm.mono I.sigma₁₂_le).aestronglyMeasurable.pow 2) 1 ?_
    filter_upwards [hYb, hB] with p h1 h2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hc : Integrable (fun p => (Y p - I.bayes p) * (I.bayes p - I.theta p)) I.law := by
    refine Integrable.of_bound ((hDm.mono I.sigma₁₂_le).aestronglyMeasurable.mul
      ((hBm.mono I.sigma₁₂_le).aestronglyMeasurable.sub I.measurable_theta.aestronglyMeasurable)) 1 ?_
    filter_upwards [hYb, hB] with p h1 h2
    have h3 := I.theta_mem p
    rw [Real.norm_eq_abs, abs_mul]
    have : |Y p - I.bayes p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have : |I.bayes p - I.theta p| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    nlinarith [abs_nonneg (Y p - I.bayes p), abs_nonneg (I.bayes p - I.theta p)]
  rw [integral_add hsq (hc.const_mul 2), integral_const_mul, hcross]
  simp [hY]

end PriorAgnosticAgg

open PriorAgnosticAgg MeasureTheory in
theorem solution (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (I : Instance.{u}) :
    regret f I = ∫ p, (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2 ∂I.law :=
  lemma_2_1' f hf hfm I
