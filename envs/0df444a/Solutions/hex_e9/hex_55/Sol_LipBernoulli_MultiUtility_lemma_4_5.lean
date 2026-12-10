-- Prove2me | solution 1 for LipBernoulli.MultiUtility.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T05:44:06.318847+00:00
-- url     : https://prove2.me/submissions/146e7cf5-58bc-4756-afba-3add1a38b147

import Mathlib
import Definitions.hex_28.hex_c0.Def_LipBernoulli_MultiUtility_Setting
import Definitions.hex_23.hex_d0.Def_LipBernoulli_MultiUtility_KR
import Theorems.hex_50.hex_da.Thm_LipBernoulli_MultiUtility_proposition_2_2

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace LipBernoulliLem45

open LipBernoulli.MultiUtility

private lemma lintegral_edist_lt_top {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] {p : Measure X} (hp : p ∈ Delta1 X) (e : X) :
    ∫⁻ x, edist x e ∂p < ∞ := by
  have : IsProbabilityMeasure p := hp.1
  have h1 : ∃ x₀ : X, ∫⁻ x, edist x x₀ ∂p < ∞ := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨x₀, ?_⟩
    have hunion : (⋃ n : ℕ, {y : X | edist y x₀ ≤ (n : ℝ≥0∞)}) = Set.univ := by
      ext y; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
      exact ⟨n, by rw [edist_dist]; exact ENNReal.ofReal_le_of_le_toReal (by simpa using hn.le)⟩
    have hexN : ∃ N : ℕ, 0 < p {y : X | edist y x₀ ≤ (N : ℝ≥0∞)} := by
      by_contra h; push Not at h
      have huniv0 : p Set.univ = 0 := by
        rw [← hunion]; exact measure_iUnion_null fun n => le_antisymm (h n) zero_le
      simp at huniv0
    obtain ⟨N, hN_pos⟩ := hexN
    let B : Set X := {y : X | edist y x₀ ≤ (N : ℝ≥0∞)}
    have hB_meas : MeasurableSet B :=
      measurableSet_le (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable measurable_const
    let g : X × X → ℝ≥0∞ := Set.indicator (Set.univ ×ˢ B) (fun z => edist z.1 x₀ - (N : ℝ≥0∞))
    have hg_le : ∀ z : X × X, g z ≤ edist z.1 z.2 := fun z => by
      dsimp only [g]
      by_cases hz : z ∈ Set.univ ×ˢ B
      · rw [Set.indicator_of_mem hz]
        exact tsub_le_iff_right.mpr ((edist_triangle z.1 z.2 x₀).trans (add_le_add_right hz.2 _))
      · rw [Set.indicator_of_notMem hz]; exact zero_le
    have hg_int : ∫⁻ z, g z ∂(p.prod p) = (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p) * p B := by
      have hmeas_f : Measurable (fun x : X => edist x x₀ - (N : ℝ≥0∞)) :=
        ((continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable).sub measurable_const
      have hg_eq : g = fun z : X × X => (edist z.1 x₀ - (N : ℝ≥0∞)) * Set.indicator B (fun _ => (1 : ℝ≥0∞)) z.2 := by
        ext ⟨x, y⟩; by_cases hy : y ∈ B <;> simp [g, hy]
      rw [hg_eq]
      have hprod_meas : Measurable (fun z : X × X =>
          (edist z.1 x₀ - (N : ℝ≥0∞)) * Set.indicator B (fun _ => (1 : ℝ≥0∞)) z.2) :=
        (hmeas_f.comp measurable_fst).mul ((measurable_const.indicator hB_meas).comp measurable_snd)
      rw [lintegral_prod _ hprod_meas.aemeasurable]
      simp_rw [lintegral_const_mul _ (measurable_const.indicator hB_meas),
        lintegral_indicator hB_meas, setLIntegral_const, one_mul, lintegral_mul_const _ hmeas_f]
    have hsub_lt : ∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p < ∞ := by
      have hprod_lt : (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p) * p B < ∞ := by
        rw [← hg_int]; exact (lintegral_mono hg_le).trans_lt hp.2
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_mul hN_pos.ne'] at hprod_lt; exact lt_irrefl ∞ hprod_lt
    have hle_add : ∫⁻ x, edist x x₀ ∂p ≤ (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p) + (N : ℝ≥0∞) * p Set.univ := by
      calc ∫⁻ x, edist x x₀ ∂p
          ≤ ∫⁻ x, ((edist x x₀ - (N : ℝ≥0∞)) + (N : ℝ≥0∞)) ∂p := lintegral_mono fun x => le_tsub_add
        _ = (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p) + (N : ℝ≥0∞) * p Set.univ := by
            rw [lintegral_add_right _ measurable_const, lintegral_const]
    exact hle_add.trans_lt (ENNReal.add_lt_top.mpr ⟨hsub_lt, ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (measure_lt_top p _)⟩)
  obtain ⟨x₀, hx₀⟩ := h1
  have hle : ∫⁻ x, edist x e ∂p ≤ (∫⁻ x, edist x x₀ ∂p) + edist x₀ e * p Set.univ := by
    calc ∫⁻ x, edist x e ∂p
        ≤ ∫⁻ x, (edist x x₀ + edist x₀ e) ∂p := lintegral_mono fun x => edist_triangle x x₀ e
      _ = (∫⁻ x, edist x x₀ ∂p) + edist x₀ e * p Set.univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hx₀, ENNReal.mul_lt_top (edist_lt_top x₀ e) (measure_lt_top p _)⟩)

private lemma mix_mem_delta1 {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] {p q : Measure X} (hp : p ∈ Delta1 X) (hq : q ∈ Delta1 X)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mix t p q ∈ Delta1 X := by
  have : IsProbabilityMeasure p := hp.1
  have : IsProbabilityMeasure q := hq.1
  have hprob : IsProbabilityMeasure (mix t p q) := ⟨by
    simp only [mix, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) ht0, sub_add_cancel, ENNReal.ofReal_one]⟩
  refine ⟨hprob, ?_⟩
  obtain ⟨e⟩ := ‹Nonempty X›
  have hm : Measurable (fun x : X => edist x e) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
  have hed_mix : ∫⁻ x, edist x e ∂(mix t p q) < ∞ := by
    simp only [mix, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_edist_lt_top hp e),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_edist_lt_top hq e)⟩
  have h1 : ∫⁻ z, edist z.1 e ∂((mix t p q).prod (mix t p q)) =
      (∫⁻ x, edist x e ∂(mix t p q)) * (mix t p q) Set.univ := by
    rw [lintegral_prod (fun z : X × X => edist z.1 e) (hm.comp measurable_fst).aemeasurable]
    simp_rw [lintegral_const, lintegral_mul_const _ hm]
  have h2 : ∫⁻ z, edist z.2 e ∂((mix t p q).prod (mix t p q)) =
      (mix t p q) Set.univ * (∫⁻ y, edist y e ∂(mix t p q)) := by
    rw [lintegral_prod (fun z : X × X => edist z.2 e) (hm.comp measurable_snd).aemeasurable]
    simp_rw [lintegral_const]; exact mul_comm _ _
  have hle : ∫⁻ z, edist z.1 z.2 ∂((mix t p q).prod (mix t p q)) ≤
      (∫⁻ x, edist x e ∂(mix t p q)) * (mix t p q) Set.univ +
      (mix t p q) Set.univ * (∫⁻ y, edist y e ∂(mix t p q)) := by
    calc ∫⁻ z, edist z.1 z.2 ∂((mix t p q).prod (mix t p q))
        ≤ ∫⁻ z, (edist z.1 e + edist z.2 e) ∂((mix t p q).prod (mix t p q)) :=
          lintegral_mono fun z => by rw [edist_comm z.2 e]; exact edist_triangle z.1 e z.2
      _ = (∫⁻ z, edist z.1 e ∂((mix t p q).prod (mix t p q))) +
          ∫⁻ z, edist z.2 e ∂((mix t p q).prod (mix t p q)) :=
          lintegral_add_right _ (hm.comp measurable_snd)
      _ = (∫⁻ x, edist x e ∂(mix t p q)) * (mix t p q) Set.univ +
          (mix t p q) Set.univ * (∫⁻ y, edist y e ∂(mix t p q)) := by rw [h1, h2]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top hed_mix (measure_lt_top _ _),
     ENNReal.mul_lt_top (measure_lt_top _ _) hed_mix⟩)

private lemma mix_zero {X : Type*} [MeasurableSpace X] (p q : Measure X) : mix 0 p q = p := by
  simp [mix]

private lemma mix_one {X : Type*} [MeasurableSpace X] (p q : Measure X) : mix 1 p q = q := by
  simp [mix]

private lemma mix_comm {X : Type*} [MeasurableSpace X] (t : ℝ) (p q : Measure X) :
    mix (1 - t) p q = mix t q p := by
  simp [mix, add_comm]

private lemma toSM_eq {X : Type*} [MeasurableSpace X] (p : Measure X) [hp : IsFiniteMeasure p] :
    toSM p = p.toSignedMeasure := by
  unfold toSM; exact dif_pos hp

private lemma toSM_mix {X : Type*} [MeasurableSpace X] {p q : Measure X}
    [IsFiniteMeasure p] [IsFiniteMeasure q] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    toSM (mix t p q) = (1 - t) • toSM p + t • toSM q := by
  have hfin : IsFiniteMeasure (mix t p q) := ⟨by
    simp only [mix, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top p _),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top q _)⟩⟩
  rw [toSM_eq (mix t p q), toSM_eq p, toSM_eq q]
  ext E hE
  simp only [Measure.toSignedMeasure_apply, if_pos hE, add_apply, smul_apply, smul_eq_mul,
    Measure.real, mix, Measure.add_apply, Measure.smul_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top p _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top q _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - t), ENNReal.toReal_ofReal ht0]

private lemma diff_mix {X : Type*} [MeasurableSpace X] {p q p' q' : Measure X}
    [IsFiniteMeasure p] [IsFiniteMeasure q] [IsFiniteMeasure p'] [IsFiniteMeasure q']
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    diff (mix t p p') (mix t q q') = (1 - t) • diff p q + t • diff p' q' := by
  unfold diff
  rw [toSM_mix ht0 ht1, toSM_mix ht0 ht1]
  ext E hE
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

private lemma measure_eq_of_toSM_eq {X : Type*} [MeasurableSpace X] {p q : Measure X}
    [IsFiniteMeasure p] [IsFiniteMeasure q] (h : toSM p = toSM q) : p = q := by
  rw [toSM_eq p, toSM_eq q] at h
  ext E hE
  have hE' := congrArg (fun s : SignedMeasure X => s E) h
  simp only [Measure.toSignedMeasure_apply, if_pos hE, Measure.real] at hE'
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top p _) (measure_ne_top q _)).mp hE'

private lemma r_mix_of_r {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {R : Measure X → Measure X → Prop} (hpre : IsPreorderOn (Delta1 X) R) (haff : IsAffine (Delta1 X) R)
    {p q p' q' : Measure X} (hp : p ∈ Delta1 X) (hq : q ∈ Delta1 X) (hp' : p' ∈ Delta1 X) (hq' : q' ∈ Delta1 X)
    (hpq : R p q) (hp'q' : R p' q') {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    R (mix t p p') (mix t q q') := by
  by_cases h0 : t = 0
  · subst h0; simpa [mix_zero] using hpq
  by_cases h1 : t = 1
  · subst h1; simpa [mix_one] using hp'q'
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 h1
  have hstep1 : R (mix t p p') (mix t q p') := (haff p hp q hq p' hp' t ht0 ht_lt1).mp hpq
  have hstep2 : R (mix t q p') (mix t q q') := by
    have h2 := (haff p' hp' q' hq' q hq (1 - t) (by linarith) (by linarith)).mp hp'q'
    rwa [LipBernoulliLem45.mix_comm, LipBernoulliLem45.mix_comm] at h2
  exact hpre.2 _ (mix_mem_delta1 hp hp' ht0 ht1) _ (mix_mem_delta1 hq hp' ht0 ht1)
    _ (mix_mem_delta1 hq hq' ht0 ht1) hstep1 hstep2

end LipBernoulliLem45

open LipBernoulli.MultiUtility

theorem solution {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (R : Measure X → Measure X → Prop) (hpre : IsPreorderOn (Delta1 X) R)
    (hlip : IsLipschitzPref R) (haff : IsAffine (Delta1 X) R) :
    coneC R ⊆ KR X ∧
    (∀ a ∈ coneC R, ∀ b ∈ coneC R, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • a + t • b ∈ coneC R) ∧
    (∀ σ ∈ KR X, σ ∉ coneC R →
      ∃ r : ℝ, 0 < r ∧ ∀ μ ∈ coneC R, ENNReal.ofReal r ≤ krNorm (σ - μ)) ∧
    (∀ p ∈ Delta1 X, ∀ q ∈ Delta1 X, (R p q ↔ diff p q ∈ coneC R)) := by
  by_cases hne : Nonempty X
  · have : Nonempty X := hne
    have hprop22 := proposition_2_2 (X := X)
    -- 1. `coneC R ⊆ KR X`
    have hsub : coneC R ⊆ KR X := by
      rintro σ ⟨α, hα, p, hp, q, hq, _, rfl⟩
      rw [hprop22.1]
      exact ⟨α, hα, p, hp, q, hq, rfl⟩
    -- 2. Convexity of `coneC R`
    have hconv : ∀ a ∈ coneC R, ∀ b ∈ coneC R, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (1 - t) • a + t • b ∈ coneC R := by
      rintro a ⟨α, hα, p, hp, q, hq, hpq, rfl⟩ b ⟨β, hβ, p', hp', q', hq', hp'q', rfl⟩ t ht0 ht1
      have : IsProbabilityMeasure p := hp.1
      have : IsProbabilityMeasure q := hq.1
      have : IsProbabilityMeasure p' := hp'.1
      have : IsProbabilityMeasure q' := hq'.1
      set c₁ : ℝ := (1 - t) * α
      set c₂ : ℝ := t * β
      have hc₁ : 0 ≤ c₁ := mul_nonneg (by linarith) hα
      have hc₂ : 0 ≤ c₂ := mul_nonneg ht0 hβ
      by_cases hsum0 : c₁ + c₂ = 0
      · have hc10 : c₁ = 0 := by linarith
        have hc20 : c₂ = 0 := by linarith
        refine ⟨0, le_rfl, p, hp, q, hq, hpq, ?_⟩
        ext E hE
        simp only [add_apply, smul_apply, smul_eq_mul, zero_mul]
        have h1 : (1 - t) * (α * diff p q E) = c₁ * diff p q E := by dsimp only [c₁]; ring
        have h2 : t * (β * diff p' q' E) = c₂ * diff p' q' E := by dsimp only [c₂]; ring
        rw [h1, h2, hc10, hc20]; ring
      · have hsum_pos : 0 < c₁ + c₂ := lt_of_le_of_ne (add_nonneg hc₁ hc₂) (Ne.symm hsum0)
        set s : ℝ := c₂ / (c₁ + c₂)
        have hs0 : 0 ≤ s := div_nonneg hc₂ hsum_pos.le
        have hs1 : s ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
        have h1ms : 1 - s = c₁ / (c₁ + c₂) := by dsimp only [s]; field_simp [hsum_pos.ne']; ring
        refine ⟨c₁ + c₂, hsum_pos.le, mix s p p', LipBernoulliLem45.mix_mem_delta1 hp hp' hs0 hs1,
          mix s q q', LipBernoulliLem45.mix_mem_delta1 hq hq' hs0 hs1,
          LipBernoulliLem45.r_mix_of_r hpre haff hp hq hp' hq' hpq hp'q' hs0 hs1, ?_⟩
        rw [LipBernoulliLem45.diff_mix hs0 hs1]
        ext E hE
        simp only [add_apply, smul_apply, smul_eq_mul, h1ms]
        have hA : (c₁ + c₂) * (c₁ / (c₁ + c₂)) = c₁ := mul_div_cancel₀ c₁ hsum_pos.ne'
        have hB : (c₁ + c₂) * s = c₂ := mul_div_cancel₀ c₂ hsum_pos.ne'
        dsimp only [c₁, c₂] at hA hB ⊢
        calc (1 - t) * (α * diff p q E) + t * (β * diff p' q' E)
            = ((1 - t) * α) * diff p q E + (t * β) * diff p' q' E := by ring
          _ = ((c₁ + c₂) * (c₁ / (c₁ + c₂))) * diff p q E + ((c₁ + c₂) * s) * diff p' q' E := by rw [hA, hB]
          _ = (c₁ + c₂) * (c₁ / (c₁ + c₂) * diff p q E + s * diff p' q' E) := by ring
    -- 4. `R p q ↔ diff p q ∈ coneC R`
    have hiff : ∀ p ∈ Delta1 X, ∀ q ∈ Delta1 X, (R p q ↔ diff p q ∈ coneC R) := by
      intro p hp q hq
      constructor
      · intro hpq; exact ⟨1, zero_le_one, p, hp, q, hq, hpq, by simp⟩
      · rintro ⟨α, hα, p', hp', q', hq', hp'q', heq⟩
        have : IsProbabilityMeasure p := hp.1
        have : IsProbabilityMeasure q := hq.1
        have : IsProbabilityMeasure p' := hp'.1
        have : IsProbabilityMeasure q' := hq'.1
        by_cases hα0 : α = 0
        · subst hα0
          rw [zero_smul] at heq
          have hpq_eq : p = q := LipBernoulliLem45.measure_eq_of_toSM_eq (sub_eq_zero.mp heq)
          subst hpq_eq; exact hpre.1 p hp
        · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
          set lam : ℝ := 1 / (1 + α)
          have hlam0 : 0 < lam := div_pos zero_lt_one (by linarith)
          have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have h1ml : 1 - lam = α / (1 + α) := by dsimp only [lam]; field_simp [show (1 + α : ℝ) ≠ 0 by linarith]; ring
          have hmix_eq : mix (1 - lam) p q' = mix (1 - lam) q p' := by
            have : IsProbabilityMeasure (mix (1 - lam) p q') :=
              (LipBernoulliLem45.mix_mem_delta1 hp hq' (by linarith) (by linarith)).1
            have : IsProbabilityMeasure (mix (1 - lam) q p') :=
              (LipBernoulliLem45.mix_mem_delta1 hq hp' (by linarith) (by linarith)).1
            refine LipBernoulliLem45.measure_eq_of_toSM_eq ?_
            rw [LipBernoulliLem45.toSM_mix (by linarith) (by linarith),
                LipBernoulliLem45.toSM_mix (by linarith) (by linarith)]
            ext E hE
            have hE' := congrArg (fun s : SignedMeasure X => s E) heq
            simp only [diff, sub_apply, add_apply, smul_apply, smul_eq_mul, h1ml] at hE' ⊢
            have hden : (1 + α : ℝ) ≠ 0 := by linarith
            have h1m : 1 - α / (1 + α) = lam := by dsimp only [lam]; field_simp [hden]; ring
            rw [h1m]
            have h1 : lam * toSM p E + α / (1 + α) * toSM q' E - (lam * toSM q E + α / (1 + α) * toSM p' E) =
                (1 / (1 + α)) * ((toSM p E - toSM q E) - α * (toSM p' E - toSM q' E)) := by
              dsimp only [lam]; field_simp [hden]; ring
            rw [hE', sub_self, mul_zero] at h1
            linarith
          have hr1 : R (mix (1 - lam) q p') (mix (1 - lam) q q') := by
            have h1 := (haff p' hp' q' hq' q hq lam hlam0.le hlam1).mp hp'q'
            rwa [← LipBernoulliLem45.mix_comm lam q p', ← LipBernoulliLem45.mix_comm lam q q'] at h1
          rw [← hmix_eq] at hr1
          exact (haff p hp q hq q' hq' (1 - lam) (by linarith) (by linarith)).mpr hr1
    -- 3. Metric closedness of `coneC R` in `KR X`
    have hclosed : ∀ σ ∈ KR X, σ ∉ coneC R →
        ∃ r : ℝ, 0 < r ∧ ∀ μ ∈ coneC R, ENNReal.ofReal r ≤ krNorm (σ - μ) := by
      intro σ hσ hnotC
      rw [hprop22.1] at hσ
      obtain ⟨α, hα, p, hp, q, hq, rfl⟩ := hσ
      have hα_pos : 0 < α := by
        by_contra hle
        have hα0 : α = 0 := le_antisymm (le_of_not_gt hle) hα
        subst hα0
        exact hnotC ⟨0, le_rfl, p, hp, p, hp, hpre.1 p hp, by simp⟩
      have hnotR : ¬ R p q := fun hpq => hnotC ⟨α, hα, p, hp, q, hq, hpq, rfl⟩
      obtain ⟨K, hK_pos, hK⟩ := hlip q hq p hp hnotR
      refine ⟨α * K, mul_pos hα_pos hK_pos, fun μ hμ => ?_⟩
      by_contra hlt; push Not at hlt
      obtain ⟨β, hβ, p₁, hp₁, q₁, hq₁, hp₁q₁, rfl⟩ := hμ
      have : IsProbabilityMeasure p := hp.1
      have : IsProbabilityMeasure q := hq.1
      have : IsProbabilityMeasure p₁ := hp₁.1
      have : IsProbabilityMeasure q₁ := hq₁.1
      have hαβ_pos : 0 < α + β := by linarith
      set s : ℝ := β / (α + β)
      have hs0 : 0 ≤ s := div_nonneg hβ hαβ_pos.le
      have hs1 : s < 1 := (div_lt_one hαβ_pos).mpr (by linarith)
      have h1ms : 1 - s = α / (α + β) := by dsimp only [s]; field_simp [hαβ_pos.ne']; ring
      let r₁ : Measure X := mix s p q₁
      let r₂ : Measure X := mix s q p₁
      have hr₁ : r₁ ∈ Delta1 X := LipBernoulliLem45.mix_mem_delta1 hp hq₁ hs0 hs1.le
      have hr₂ : r₂ ∈ Delta1 X := LipBernoulliLem45.mix_mem_delta1 hq hp₁ hs0 hs1.le
      have hsub_eq : α • diff p q - β • diff p₁ q₁ = (α + β) • diff r₁ r₂ := by
        rw [LipBernoulliLem45.diff_mix hs0 hs1.le]
        ext E hE
        simp only [diff, sub_apply, add_apply, smul_apply, smul_eq_mul, h1ms]
        have hA : (α + β) * (α / (α + β)) = α := mul_div_cancel₀ α hαβ_pos.ne'
        have hB : (α + β) * s = β := mul_div_cancel₀ β hαβ_pos.ne'
        calc α * (toSM p E - toSM q E) - β * (toSM p₁ E - toSM q₁ E)
            = ((α + β) * (α / (α + β))) * (toSM p E - toSM q E) + ((α + β) * s) * (toSM q₁ E - toSM p₁ E) := by
              rw [hA, hB]; ring
          _ = (α + β) * (α / (α + β) * (toSM p E - toSM q E) + s * (toSM q₁ E - toSM p₁ E)) := by ring
      rw [hsub_eq, hprop22.2.1 (α + β) hαβ_pos.le r₁ hr₁ r₂ hr₂] at hlt
      -- Symmetry of `W1`: `W1 r₂ r₁ = W1 r₁ r₂`
      have hW_symm : W1 r₂ r₁ = W1 r₁ r₂ := by
        have h1 := hprop22.2.1 1 zero_le_one r₂ hr₂ r₁ hr₁
        have h2 := hprop22.2.1 1 zero_le_one r₁ hr₁ r₂ hr₂
        have hneg_eq : (1 : ℝ) • diff r₂ r₁ = (-1 : ℝ) • ((1 : ℝ) • diff r₁ r₂) := by
          ext E hE; simp only [diff, smul_apply, sub_apply, smul_eq_mul]; ring
        have hkr12 : (1 : ℝ) • diff r₁ r₂ ∈ KR X := by
          rw [hprop22.1]; exact ⟨1, zero_le_one, r₁, hr₁, r₂, hr₂, rfl⟩
        have h3 := hprop22.2.2.2.2.2.1 (-1) _ hkr12
        rw [← hneg_eq, h1, h2] at h3
        simpa using h3
      have hW_lt_top : W1 r₁ r₂ < ∞ := by
        have hkr12 : (1 : ℝ) • diff r₁ r₂ ∈ KR X := by
          rw [hprop22.1]; exact ⟨1, zero_le_one, r₁, hr₁, r₂, hr₂, rfl⟩
        have hfin := hprop22.2.2.1 _ hkr12
        rwa [hprop22.2.1 1 zero_le_one r₁ hr₁ r₂ hr₂, ENNReal.ofReal_one, one_mul] at hfin
      have hW_bound : (α + β) * (W1 r₁ r₂).toReal < α * K := by
        have h1 : (ENNReal.ofReal (α + β) * W1 r₁ r₂).toReal < (ENNReal.ofReal (α * K)).toReal :=
          ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hαβ_pos.le,
            ENNReal.toReal_ofReal (mul_nonneg hα hK_pos.le)] at h1
      -- Take `t := (α + β) / (2 * α + β)`
      have h2αβ_pos : 0 < 2 * α + β := by linarith
      set t : ℝ := (α + β) / (2 * α + β)
      have ht0 : 0 ≤ t := div_nonneg hαβ_pos.le h2αβ_pos.le
      have ht1 : t < 1 := (div_lt_one h2αβ_pos).mpr (by linarith)
      have ht_lt : t < K / (K + (W1 r₁ r₂).toReal) := by
        rw [lt_div_iff₀ (by linarith [ENNReal.toReal_nonneg (a := W1 r₁ r₂)])]
        dsimp only [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ h2αβ_pos]
        linarith
      have hnot_mix : ¬ R (mix t p r₂) (mix t q r₁) := hK r₁ hr₁ r₂ hr₂ t ht0 ht_lt
      -- Show `R (mix t p r₂) (mix t q r₁)` via `m := mix (1/2) p q` and `u := 2*α / (2*α + β)`
      let m : Measure X := mix (1 / 2) p q
      have hm : m ∈ Delta1 X := LipBernoulliLem45.mix_mem_delta1 hp hq (by norm_num) (by norm_num)
      set u : ℝ := (2 * α) / (2 * α + β)
      have hu0 : 0 ≤ u := div_nonneg (by linarith) h2αβ_pos.le
      have hu1 : u ≤ 1 := (div_le_one h2αβ_pos).mpr (by linarith)
      have hmix_p_eq : mix t p r₂ = mix u p₁ m := by
        have : IsProbabilityMeasure (mix t p r₂) := (LipBernoulliLem45.mix_mem_delta1 hp hr₂ ht0 ht1.le).1
        have : IsProbabilityMeasure (mix u p₁ m) := (LipBernoulliLem45.mix_mem_delta1 hp₁ hm hu0 hu1).1
        refine LipBernoulliLem45.measure_eq_of_toSM_eq ?_
        have : IsProbabilityMeasure r₂ := hr₂.1
        have : IsProbabilityMeasure m := hm.1
        rw [LipBernoulliLem45.toSM_mix ht0 ht1.le, LipBernoulliLem45.toSM_mix hs0 hs1.le,
            LipBernoulliLem45.toSM_mix hu0 hu1, LipBernoulliLem45.toSM_mix (by norm_num) (by norm_num)]
        ext E hE
        simp only [add_apply, smul_apply, smul_eq_mul]
        dsimp only [t, s, u]
        field_simp [hαβ_pos.ne', h2αβ_pos.ne']; ring
      have hmix_q_eq : mix t q r₁ = mix u q₁ m := by
        have : IsProbabilityMeasure (mix t q r₁) := (LipBernoulliLem45.mix_mem_delta1 hq hr₁ ht0 ht1.le).1
        have : IsProbabilityMeasure (mix u q₁ m) := (LipBernoulliLem45.mix_mem_delta1 hq₁ hm hu0 hu1).1
        refine LipBernoulliLem45.measure_eq_of_toSM_eq ?_
        have : IsProbabilityMeasure r₁ := hr₁.1
        have : IsProbabilityMeasure m := hm.1
        rw [LipBernoulliLem45.toSM_mix ht0 ht1.le, LipBernoulliLem45.toSM_mix hs0 hs1.le,
            LipBernoulliLem45.toSM_mix hu0 hu1, LipBernoulliLem45.toSM_mix (by norm_num) (by norm_num)]
        ext E hE
        simp only [add_apply, smul_apply, smul_eq_mul]
        dsimp only [t, s, u]
        field_simp [hαβ_pos.ne', h2αβ_pos.ne']; ring
      have hR_mix : R (mix t p r₂) (mix t q r₁) := by
        rw [hmix_p_eq, hmix_q_eq]
        by_cases hβ0 : β = 0
        · have hu_eq1 : u = 1 := by dsimp only [u]; rw [hβ0, add_zero, div_self (by linarith)]
          rw [hu_eq1, LipBernoulliLem45.mix_one, LipBernoulliLem45.mix_one]
          exact hpre.1 m hm
        · have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
          have hu_lt1 : u < 1 := (div_lt_one h2αβ_pos).mpr (by linarith)
          exact (haff p₁ hp₁ q₁ hq₁ m hm u hu0 hu_lt1).mp hp₁q₁
      exact hnot_mix hR_mix
    exact ⟨hsub, hconv, hclosed, hiff⟩
  · have : IsEmpty X := not_nonempty_iff.mp hne
    have hEmpty : ∀ p : Measure X, p ∉ Delta1 X := fun p hp => by
      have : IsProbabilityMeasure p := hp.1
      have h0 : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
      have h1 : p Set.univ = 1 := measure_univ
      rw [h0, measure_empty] at h1
      exact zero_ne_one h1
    have hcone_empty : ∀ σ, σ ∉ coneC R := fun σ ⟨_, _, p, hp, _⟩ => hEmpty p hp
    exact ⟨fun σ h => False.elim (hcone_empty σ h),
      fun a ha => False.elim (hcone_empty a ha),
      fun _ _ _ => ⟨1, zero_lt_one, fun μ hμ => False.elim (hcone_empty μ hμ)⟩,
      fun p hp => False.elim (hEmpty p hp)⟩
