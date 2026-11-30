-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec9_eq_16_17_bad_event
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:56:08.455923+00:00
-- url     : https://prove2.me/submissions/c22b739c-2363-42f2-be7e-3bee296154a4

import Definitions.hex_58.hex_cf.Def_IdentityTesting39_ExactRadius_Sec9Prior

open MeasureTheory ProbabilityTheory IdentityTesting39.ExactRadius
open scoped BigOperators ENNReal

namespace Sec9B

noncomputable def kap (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

lemma kap_prob (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (kap p) := by
  constructor
  simp only [kap, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]; simp

lemma int_kap (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂kap p = p * f true + (1 - p) * f false := by
  rw [kap, integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
    (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  simp [smul_eq_mul]

lemma var_kap (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ) :
    Var[f; kap p] = p * (1 - p) * (f true - f false)^2 := by
  rw [variance_eq_integral (Measurable.of_discrete.aemeasurable), int_kap p h0 h1,
    int_kap p h0 h1]
  ring

lemma bern_eq {ι : Type} [Fintype ι] (π : ι → ℝ) :
    bernoulliProduct π = Measure.pi (fun i => kap (π i)) := rfl

/-- Integral of a coordinatewise sum under the product law. -/
lemma int_sum_pi {ι : Type} [Fintype ι] (π : ι → ℝ) (h0 : ∀ i, 0 ≤ π i) (h1 : ∀ i, π i ≤ 1)
    (X : ι → Bool → ℝ) :
    ∫ s, ∑ i, X i (s i) ∂bernoulliProduct π = ∑ i, (π i * X i true + (1 - π i) * X i false) := by
  haveI := fun i => kap_prob (π i) (h0 i) (h1 i)
  rw [bern_eq, integral_finset_sum _ (fun i _ => Integrable.of_finite)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← int_kap (π i) (h0 i) (h1 i)]
  have hm := (measurePreserving_eval (fun i => kap (π i)) i)
  rw [← hm.map_eq, integral_map (measurable_pi_apply i).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]

lemma var_sum {ι : Type} [Fintype ι] (π : ι → ℝ) (h0 : ∀ i, 0 ≤ π i) (h1 : ∀ i, π i ≤ 1)
    (X : ι → Bool → ℝ) :
    Var[fun s => ∑ i, X i (s i); bernoulliProduct π] =
      ∑ i, π i * (1 - π i) * (X i true - X i false)^2 := by
  haveI := fun i => kap_prob (π i) (h0 i) (h1 i)
  have := variance_sum_pi (μ := fun i => kap (π i)) (X := X) (fun i => MemLp.of_discrete)
  rw [bern_eq]
  have hfun : (fun s : ι → Bool => ∑ i, X i (s i)) = ∑ i, fun s : ι → Bool => X i (s i) := by
    ext s; simp [Finset.sum_apply]
  rw [hfun, this]
  exact Finset.sum_congr rfl fun i _ => var_kap (π i) (h0 i) (h1 i) (X i)

end Sec9B

namespace Sec9B

/-- C.3: per-coordinate split of the raw second moment. -/
lemma w_le (q w : ℝ) (hq : 0 ≤ q) (hw : 0 ≤ w) :
    w ≤ q * Real.sqrt (2 * collisionCost q w) + 2 * collisionCost q w := by
  unfold collisionCost
  have hΦ0 : 0 ≤ w^2/(q^2+w) := div_nonneg (sq_nonneg _) (by positivity)
  rcases le_or_gt w (q^2) with h | h
  · rcases eq_or_lt_of_le hw with h0 | hwpos
    · rw [← h0]; simp
    have hqpos : 0 < q := by
      rcases eq_or_lt_of_le hq with hq0 | hq0
      · rw [← hq0] at h; nlinarith
      · exact hq0
    have hden : 0 < q^2 + w := by positivity
    have hk : w^2 ≤ (q * Real.sqrt (2 * (w^2/(q^2+w))))^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [show q^2 * (2 * (w^2/(q^2+w))) = w^2 * (2*q^2/(q^2+w)) by field_simp]
      have : 1 ≤ 2*q^2/(q^2+w) := by rw [le_div_iff₀ hden]; linarith
      nlinarith
    have h2 : w ≤ q * Real.sqrt (2 * (w^2/(q^2+w))) := by
      have := Real.sqrt_le_sqrt hk
      rwa [Real.sqrt_sq hw, Real.sqrt_sq (by positivity)] at this
    linarith
  · have hden : 0 < q^2 + w := by nlinarith
    have : w ≤ 2 * (w^2/(q^2+w)) := by
      rw [mul_div_assoc', le_div_iff₀ hden]; nlinarith
    have := mul_nonneg hq (Real.sqrt_nonneg (2 * (w^2/(q^2+w))))
    linarith

end Sec9B

set_option maxHeartbeats 1000000 in
open Sec9B in
theorem solution {ι : Type} [Fintype ι] (q : ι → ℝ) (ε : ℝ)
    (ℓ u π : ι → ℝ) (n j : ℝ) (hq : ProbabilityVector q) (hprep : PreparedLaws q ε ℓ u π)
    (hε : 0 < ε) (hn : 1 ≤ n) (hj : 0 ≤ j)
    (hM : n * (∑ i, triangularCost (q i) (twoPointMean ℓ u π i)) ≤ j)
    (hC : n^2 * (∑ i, collisionCost (q i) (twoPointDisplacement q ℓ u π i)) ≤ j) :
    IsProbabilityMeasure (bernoulliProduct π) ∧
    n * (∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂bernoulliProduct π) ≤
      Real.sqrt (2*j) + 4*j ∧
    (bernoulliProduct π {s | ¬ GoodNormalization q ε (twoPointDraw ℓ u s)}).toReal ≤
      8 * (Real.sqrt (2*j) + 4*j) / ε^2 := by
  have hpi0 : ∀ i, 0 ≤ π i := fun i => by have := (hprep.1 i).2.2.2.1; linarith
  have hpi1 : ∀ i, π i ≤ 1 := fun i => (hprep.1 i).2.2.2.2.1
  haveI hk := fun i => kap_prob (π i) (hpi0 i) (hpi1 i)
  have hρ : IsProbabilityMeasure (bernoulliProduct π) := by rw [bern_eq]; infer_instance
  refine ⟨hρ, ?_⟩
  set ρ := bernoulliProduct π with hρdef
  have hnpos : 0 < n := by linarith
  set X : ι → Bool → ℝ := fun i b => if b then ℓ i else u i with hX
  have hdraw : ∀ s, (∑ i, twoPointDraw ℓ u s i) = ∑ i, X i (s i) := fun s => rfl
  set r := twoPointMean ℓ u π with hr
  set w := twoPointDisplacement q ℓ u π with hw
  have hq0 : ∀ i, 0 ≤ q i := hq.1
  have hq1 : ∑ i, q i = 1 := hq.2
  -- coordinate facts
  have hrq : ∀ i, r i ≤ q i := by
    intro i; obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hprep.1 i
    simp only [hr, twoPointMean]; nlinarith
  have hr0 : ∀ i, 0 ≤ r i := by
    intro i; obtain ⟨h1, h2, h3, h4, h5, -⟩ := hprep.1 i
    simp only [hr, twoPointMean]; nlinarith
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i; simp only [hw, twoPointDisplacement]
    have := hpi0 i; have := hpi1 i; positivity
  have hvar_le : ∀ i, π i * (1 - π i) * (X i true - X i false)^2 ≤ w i := by
    intro i
    have e : w i = π i * (1 - π i) * (ℓ i - u i)^2 + (r i - q i)^2 := by
      simp only [hw, hr, twoPointDisplacement, twoPointMean]; ring
    have hX1 : X i true = ℓ i := rfl
    have hX0 : X i false = u i := rfl
    rw [hX1, hX0, e]; nlinarith [sq_nonneg (r i - q i)]
  -- V bound
  set Φ := ∑ i, collisionCost (q i) (w i) with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun i _ => by
    unfold collisionCost; exact div_nonneg (sq_nonneg _) (by have := hw0 i; positivity)
  have hΦj : Φ ≤ j / n^2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have hsumw : ∑ i, w i ≤ Real.sqrt (2 * Φ) + 2 * Φ := by
    have h1 : ∑ i, w i ≤ ∑ i, (q i * Real.sqrt (2 * collisionCost (q i) (w i)) +
        2 * collisionCost (q i) (w i)) := Finset.sum_le_sum fun i _ => w_le _ _ (hq0 i) (hw0 i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ q
      (fun i => Real.sqrt (2 * collisionCost (q i) (w i)))
    have hq2 : ∑ i, q i ^ 2 ≤ 1 := by
      rw [← hq1]; refine Finset.sum_le_sum fun i _ => ?_
      have : q i ≤ 1 := by rw [← hq1]; exact Finset.single_le_sum (fun j _ => hq0 j) (Finset.mem_univ i)
      nlinarith [hq0 i]
    have h3 : ∑ i, Real.sqrt (2 * collisionCost (q i) (w i)) ^ 2 = 2 * Φ := by
      rw [hΦ, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt ?_
      unfold collisionCost; have := hw0 i; positivity
    rw [h3] at h2
    have h4 : Real.sqrt (∑ i, q i ^ 2) ≤ 1 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hq2
    have h5 := Real.sqrt_nonneg (2 * Φ)
    nlinarith [Real.sqrt_nonneg (∑ i, q i ^ 2)]
  have hnV : n * ∑ i, w i ≤ Real.sqrt (2*j) + 2*j := by
    have hs : Real.sqrt (2 * Φ) ≤ Real.sqrt (2*j) / n := by
      rw [show Real.sqrt (2*j) / n = Real.sqrt (2*j / n^2) by
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hnpos.le]]
      apply Real.sqrt_le_sqrt
      rw [mul_div_assoc]; linarith
    have : n * (Real.sqrt (2 * Φ) + 2 * Φ) ≤ Real.sqrt (2*j) + 2*j := by
      have e1 : n * Real.sqrt (2 * Φ) ≤ Real.sqrt (2*j) := by
        have := mul_le_mul_of_nonneg_left hs hnpos.le
        rwa [mul_div_cancel₀ _ hnpos.ne'] at this
      have e2 : n * (2 * Φ) ≤ 2 * j := by
        have : n^2 * Φ ≤ j := by rw [le_div_iff₀ (by positivity)] at hΦj; linarith
        nlinarith
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hsumw hnpos.le) this
  -- mean defect
  have hEZ : ∫ s, ∑ i, X i (s i) ∂ρ = ∑ i, r i := by
    rw [hρdef, int_sum_pi π hpi0 hpi1]; rfl
  set δ := ∑ i, (q i - r i) with hδ
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun i _ => by linarith [hrq i]
  have hδ2 : n * δ^2 ≤ 2 * j := by
    set S := Finset.univ.filter (fun i => 0 < q i + r i)
    have hzero : ∀ i, i ∉ S → q i - r i = 0 := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have := hq0 i; have := hr0 i; linarith
    have hδS : ∑ i ∈ S, (q i - r i) = δ :=
      Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hzero i hi)
    have hgS : ∑ i ∈ S, (q i + r i) ≤ 2 := by
      calc ∑ i ∈ S, (q i + r i) ≤ ∑ i, (q i + r i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              (fun i _ _ => add_nonneg (hq0 i) (hr0 i))
        _ ≤ ∑ i, (q i + q i) := Finset.sum_le_sum fun i _ => by linarith [hrq i]
        _ = 2 := by rw [Finset.sum_add_distrib, hq1]; norm_num
    have hTS : ∑ i ∈ S, (q i - r i)^2 / (q i + r i) ≤ ∑ i, triangularCost (q i) (r i) := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
        unfold triangularCost; rw [show r i - q i = 0 by have := hzero i hi; linarith]; simp)]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold triangularCost; rw [add_comm (r i), ← neg_sub, neg_sq]
    have hMj : ∑ i, triangularCost (q i) (r i) ≤ j / n := by
      rw [le_div_iff₀ hnpos]; linarith
    by_cases hgpos : 0 < ∑ i ∈ S, (q i + r i)
    · have hsed := Finset.sq_sum_div_le_sum_sq_div S (fun i => q i - r i)
        (g := fun i => q i + r i) (fun i hi => (Finset.mem_filter.1 hi).2)
      rw [hδS] at hsed
      have : δ^2 / 2 ≤ j / n := le_trans (div_le_div_of_nonneg_left (sq_nonneg _) hgpos hgS)
        (hsed.trans (hTS.trans hMj))
      rw [div_le_div_iff₀ (by norm_num) hnpos] at this
      linarith
    · have hS0 : ∑ i ∈ S, (q i + r i) = 0 := le_antisymm (not_lt.1 hgpos)
        (Finset.sum_nonneg fun i _ => add_nonneg (hq0 i) (hr0 i))
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => add_nonneg (hq0 i) (hr0 i))] at hS0
      have : δ = 0 := by
        rw [← hδS]; exact Finset.sum_eq_zero fun i hi => by
          have := hS0 i hi; have := hq0 i; have := hr0 i
          have : q i = 0 := by linarith
          linarith
      rw [this]; linarith
  -- second moment of Z - 1
  have hVarZ : Var[fun s => ∑ i, X i (s i); ρ] = ∑ i, π i * (1 - π i) * (X i true - X i false)^2 :=
    var_sum π hpi0 hpi1 X
  have hEZ2 : ∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂ρ =
      ∑ i, π i * (1 - π i) * (X i true - X i false)^2 + δ^2 := by
    have hm : MemLp (fun s : ι → Bool => ∑ i, X i (s i) - 1) 2 ρ := MemLp.of_discrete
    have h1 := variance_eq_sub hm
    rw [variance_sub_const (Measurable.of_discrete.aestronglyMeasurable), hVarZ] at h1
    have h2 : ∫ s, (∑ i, X i (s i) - 1) ∂ρ = -δ := by
      rw [integral_sub Integrable.of_finite (integrable_const _), hEZ, integral_const]
      simp [hδ, Finset.sum_sub_distrib, hq1]
    rw [h2] at h1
    simp only [hdraw]
    have : ∫ s, (∑ i, X i (s i) - 1)^2 ∂ρ = ∫ s, ((fun s => ∑ i, X i (s i) - 1)^2) s ∂ρ := rfl
    rw [this]; linarith [neg_sq δ]
  have hV : ∑ i, π i * (1 - π i) * (X i true - X i false)^2 ≤ ∑ i, w i :=
    Finset.sum_le_sum fun i _ => hvar_le i
  have hnZ : n * (∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂ρ) ≤ Real.sqrt (2*j) + 4*j := by
    rw [hEZ2]; nlinarith [mul_le_mul_of_nonneg_left hV hnpos.le]
  refine ⟨hnZ, ?_⟩
  -- the bad event
  set Y : ι → Bool → ℝ := fun i b => max (q i - X i b) 0 with hY
  have hD : ∀ s, totalDeficit q (twoPointDraw ℓ u s) = ∑ i, Y i (s i) := fun s => rfl
  have hY1 : ∀ i, Y i true = q i - ℓ i := fun i => by
    simp only [hY, hX, if_true]; exact max_eq_left (by linarith [(hprep.1 i).2.1])
  have hY0 : ∀ i, Y i false = 0 := fun i => by
    simp only [hY, hX, Bool.false_eq_true, if_false]; exact max_eq_right (by linarith [(hprep.1 i).2.2.1])
  have hED : ∫ s, ∑ i, Y i (s i) ∂ρ = ε := by
    rw [hρdef, int_sum_pi π hpi0 hpi1]; simp_rw [hY1, hY0, mul_zero, add_zero]; exact hprep.2
  have hVD : Var[fun s => ∑ i, Y i (s i); ρ] ≤ ∑ i, w i := by
    rw [var_sum π hpi0 hpi1 Y]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hV
    rw [hY1, hY0]
    simp only [hX, if_true, Bool.false_eq_true, if_false]
    obtain ⟨h1, h2, h3, -⟩ := hprep.1 i
    have := hpi0 i; have := hpi1 i
    apply mul_le_mul_of_nonneg_left _ (by nlinarith)
    nlinarith
  have hsub : {s | ¬ GoodNormalization q ε (twoPointDraw ℓ u s)} ⊆
      {s | ε/2 ≤ |(∑ i, Y i (s i)) - ∫ s, ∑ i, Y i (s i) ∂ρ|} ∪
      {s | (ε/2)^2 ≤ (∑ i, twoPointDraw ℓ u s i - 1)^2} := by
    intro s hs
    simp only [Set.mem_setOf_eq, GoodNormalization, not_and_or, not_le, not_lt] at hs
    rw [hED]
    rcases hs with h | h
    · left; simp only [Set.mem_setOf_eq]; rw [← hD, abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · by_cases hd : ε/2 ≤ totalDeficit q (twoPointDraw ℓ u s)
      · right; simp only [Set.mem_setOf_eq]
        have hE0 : totalExcess q (twoPointDraw ℓ u s) = 0 :=
          le_antisymm h (Finset.sum_nonneg fun i _ => le_max_right _ _)
        have hDE : totalDeficit q (twoPointDraw ℓ u s) - totalExcess q (twoPointDraw ℓ u s) =
            1 - ∑ i, twoPointDraw ℓ u s i := by
          rw [totalDeficit, totalExcess, ← Finset.sum_sub_distrib, ← hq1, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases le_total (twoPointDraw ℓ u s i) (q i) with h' | h'
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        rw [hE0, sub_zero] at hDE
        have : ε/2 ≤ 1 - ∑ i, twoPointDraw ℓ u s i := hDE ▸ hd
        nlinarith
      · left; simp only [Set.mem_setOf_eq]; push_neg at hd
        rw [← hD, abs_sub_comm, abs_of_pos (by linarith)]; linarith
  have hcheb := meas_ge_le_variance_div_sq (μ := ρ) (X := fun s => ∑ i, Y i (s i))
    MemLp.of_discrete (c := ε/2) (by positivity)
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := ρ)
    (f := fun s => (∑ i, twoPointDraw ℓ u s i - 1)^2)
    (Filter.Eventually.of_forall fun s => sq_nonneg _) Integrable.of_finite ((ε/2)^2)
  have hA : (ρ {s | ε/2 ≤ |(∑ i, Y i (s i)) - ∫ s, ∑ i, Y i (s i) ∂ρ|}).toReal ≤
      Var[fun s => ∑ i, Y i (s i); ρ] / (ε/2)^2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at this
  have hB : ρ.real {s | (ε/2)^2 ≤ (∑ i, twoPointDraw ℓ u s i - 1)^2} ≤
      (∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂ρ) / (ε/2)^2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hmark
  have hU := measureReal_union_le (μ := ρ) {s | ε/2 ≤ |(∑ i, Y i (s i)) - ∫ s, ∑ i, Y i (s i) ∂ρ|}
      {s | (ε/2)^2 ≤ (∑ i, twoPointDraw ℓ u s i - 1)^2}
  have hmono := measureReal_mono (μ := ρ) hsub
  simp only [measureReal_def] at hU hmono hB
  have hVD' : Var[fun s => ∑ i, Y i (s i); ρ] ≤ Real.sqrt (2*j) + 2*j := by
    have : ∑ i, w i ≤ n * ∑ i, w i := le_mul_of_one_le_left
      (Finset.sum_nonneg fun i _ => hw0 i) hn
    linarith
  have hZ' : ∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂ρ ≤ Real.sqrt (2*j) + 4*j := by
    have h0 : 0 ≤ ∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂ρ :=
      integral_nonneg fun s => sq_nonneg _
    have : ∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂ρ ≤
        n * ∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂ρ := le_mul_of_one_le_left h0 hn
    linarith
  have hε2 : 0 < (ε/2)^2 := by positivity
  have hfin : Var[fun s => ∑ i, Y i (s i); ρ] / (ε/2)^2 +
      (∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂ρ) / (ε/2)^2 ≤
      8 * (Real.sqrt (2*j) + 4*j) / ε^2 := by
    rw [← add_div, div_le_div_iff₀ hε2 (by positivity)]
    have hsj := Real.sqrt_nonneg (2*j)
    nlinarith
  linarith
