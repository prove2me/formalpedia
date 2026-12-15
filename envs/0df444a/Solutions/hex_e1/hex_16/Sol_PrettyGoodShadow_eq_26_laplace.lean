-- Prove2me | solution 1 for PrettyGoodShadow.eq_26_laplace
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:06:49.086914+00:00
-- url     : https://prove2.me/submissions/e5d477f2-d7da-4341-8fa1-3ea8a626bae8

import Mathlib
import Definitions.hex_35.hex_07.Def_PrettyGoodShadow_laplaceRisk

open MeasureTheory

open PrettyGoodShadow

/-- generic weight -/
private noncomputable def gW (c : Bool) (a b : ℝ) {m : ℕ} (z : Fin m → Bool) : ℝ :=
  ∏ i, if z i = c then a else b

private noncomputable def gT (c : Bool) {m : ℕ} (z : Fin m → Bool) : ℝ :=
  ∑ i, if z i = c then (1 : ℝ) else 0

private lemma gW_nonneg (c : Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {m : ℕ} (z : Fin m → Bool) :
    0 ≤ gW c a b z := by
  unfold gW
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> assumption

private lemma gW_sum (c : Bool) (a b : ℝ) (hab : a + b = 1) (m : ℕ) :
    ∑ z : Fin m → Bool, gW c a b z = 1 := by
  unfold gW
  have := (Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
    (fun _ (x : Bool) => if x = c then a else b)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  have h2 : (∑ x : Bool, if x = c then a else b) = 1 := by
    cases c <;> simp <;> linarith
  simp only [h2, Finset.prod_const_one]

private lemma gT_nonneg (c : Bool) {m : ℕ} (z : Fin m → Bool) : 0 ≤ gT c z := by
  unfold gT
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> norm_num

private lemma gT_add {m : ℕ} (z : Fin m → Bool) : gT true z + gT false z = m := by
  unfold gT
  rw [← Finset.sum_add_distrib]
  have : ∀ i : Fin m, ((if z i = true then (1:ℝ) else 0) + if z i = false then (1:ℝ) else 0) = 1 := by
    intro i; cases z i <;> simp
  simp [this]

private lemma key (c : Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (m : ℕ) :
    ∑ z : Fin m → Bool, gW c a b z * (((m : ℝ) + 1) * a / (gT c z + 1)) ≤ 1 := by
  -- h on strings of length m+1
  set h : (Fin (m + 1) → Bool) → ℝ := fun z' => gW c a b z' / gT c z' with hh
  have h1 : ∀ (i : Fin (m + 1)) (z : Fin m → Bool),
      h (Fin.insertNth i c z) = gW c a b z * (a / (gT c z + 1)) := by
    intro i z
    simp only [hh, gW, gT]
    rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, if_true]
    ring
  have h2 : ∀ i : Fin (m + 1),
      ∑ z' : Fin (m + 1) → Bool, (if z' i = c then h z' else 0) =
        ∑ z : Fin m → Bool, h (Fin.insertNth i c z) := by
    intro i
    rw [← (Fin.insertNthEquiv (fun _ => Bool) i).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    cases c <;> simp <;> exact Finset.sum_congr rfl (fun _ _ => rfl)
  have h3 : ∑ z' : Fin (m + 1) → Bool, gT c z' * h z' =
      ∑ z : Fin m → Bool, gW c a b z * (((m : ℝ) + 1) * a / (gT c z + 1)) := by
    have : ∀ z' : Fin (m + 1) → Bool, gT c z' * h z' = ∑ i, (if z' i = c then h z' else 0) := by
      intro z'
      simp only [gT, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_comm]
    simp only [h2, h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    push_cast
    ring
  rw [← h3]
  calc ∑ z' : Fin (m + 1) → Bool, gT c z' * h z'
      ≤ ∑ z' : Fin (m + 1) → Bool, gW c a b z' := by
        apply Finset.sum_le_sum
        intro z' _
        have hw := gW_nonneg c ha hb z'
        simp only [hh]
        by_cases h0 : gT c z' = 0
        · simp [h0, hw]
        · rw [mul_div_cancel₀ _ h0]
    _ = 1 := gW_sum c a b hab _

private lemma coinWeight_eq {m : ℕ} (θ : ℝ) (z : Fin m → Bool) :
    coinWeight θ z = gW true θ (1 - θ) z := by
  simp [coinWeight, gW]

private lemma coinWeight_eq' {m : ℕ} (θ : ℝ) (z : Fin m → Bool) :
    coinWeight θ z = gW false (1 - θ) θ z := by
  simp only [coinWeight, gW]
  apply Finset.prod_congr rfl
  intro i _
  cases z i <;> simp

private lemma term_le {θ c u : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c) (hu : 0 < u) :
    θ * Real.log (θ / (u / c)) ≤ θ * (Real.log c + θ / u - 1) := by
  rcases hθ.eq_or_lt with h | h
  · simp [← h]
  · apply mul_le_mul_of_nonneg_left _ hθ
    have : θ / (u / c) = c * (θ / u) := by field_simp
    rw [this, Real.log_mul hc.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < θ / u by positivity)
    linarith

private lemma term_ge {θ a : ℝ} (hθ : 0 ≤ θ) (ha : 0 < a) :
    θ - a ≤ θ * Real.log (θ / a) := by
  rcases hθ.eq_or_lt with h | h
  · simp [← h]; exact ha.le
  · have := Real.one_sub_inv_le_log_of_pos (show 0 < θ / a by positivity)
    have h2 : θ * (1 - (θ / a)⁻¹) = θ - a := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left this hθ]

private lemma risk_le (m : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    laplaceRisk m θ ≤ Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
  obtain ⟨h0, h1⟩ := hθ
  have h1' : 0 ≤ 1 - θ := by linarith
  set c : ℝ := ((m : ℝ) + 2) / ((m : ℝ) + 1) with hc
  have hcpos : 0 < c := by positivity
  have hsum := gW_sum true θ (1 - θ) (by ring) m
  have k1 := key true h0 h1' (by ring) m
  have k2 := key false h1' h0 (by ring) m
  have hterm : ∀ z : Fin m → Bool,
      coinWeight θ z * klBern θ (((∑ i, if z i then (1 : ℝ) else 0) + 1) / ((m : ℝ) + 2)) ≤
        gW true θ (1 - θ) z * (Real.log c - 1) +
          θ * (gW true θ (1 - θ) z * (((m : ℝ) + 1) * θ / (gT true z + 1))) +
          (1 - θ) * (gW false (1 - θ) θ z * (((m : ℝ) + 1) * (1 - θ) / (gT false z + 1))) := by
    intro z
    have hw := gW_nonneg true h0 h1' z
    rw [← coinWeight_eq' θ z, coinWeight_eq θ z]
    have hS : (∑ i, if z i then (1 : ℝ) else 0) = gT true z := by simp [gT]
    rw [hS]
    have hT := gT_add z
    have hTn := gT_nonneg true z
    have hFn := gT_nonneg false z
    have e1 : (gT true z + 1) / ((m : ℝ) + 2) = ((gT true z + 1) / ((m : ℝ) + 1)) / c := by
      rw [hc]; field_simp
    have e2 : 1 - (gT true z + 1) / ((m : ℝ) + 2) = ((gT false z + 1) / ((m : ℝ) + 1)) / c := by
      rw [hc]; field_simp; linarith
    have t1 := term_le (u := (gT true z + 1) / ((m : ℝ) + 1)) h0 hcpos (by positivity)
    have t2 := term_le (u := (gT false z + 1) / ((m : ℝ) + 1)) h1' hcpos (by positivity)
    have hk : klBern θ ((gT true z + 1) / ((m : ℝ) + 2)) ≤
        (Real.log c - 1) + θ * (((m : ℝ) + 1) * θ / (gT true z + 1)) +
          (1 - θ) * (((m : ℝ) + 1) * (1 - θ) / (gT false z + 1)) := by
      unfold klBern
      rw [e2, e1]
      have e3 : θ / ((gT true z + 1) / ((m : ℝ) + 1)) = ((m : ℝ) + 1) * θ / (gT true z + 1) := by
        field_simp
      have e4 : (1 - θ) / ((gT false z + 1) / ((m : ℝ) + 1)) =
          ((m : ℝ) + 1) * (1 - θ) / (gT false z + 1) := by
        field_simp
      rw [e3] at t1
      rw [e4] at t2
      nlinarith [t1, t2]
    calc gW true θ (1 - θ) z * klBern θ ((gT true z + 1) / ((m : ℝ) + 2))
        ≤ gW true θ (1 - θ) z * ((Real.log c - 1) + θ * (((m : ℝ) + 1) * θ / (gT true z + 1)) +
          (1 - θ) * (((m : ℝ) + 1) * (1 - θ) / (gT false z + 1))) :=
          mul_le_mul_of_nonneg_left hk hw
      _ = _ := by ring
  unfold laplaceRisk
  calc _ ≤ ∑ z : Fin m → Bool, (gW true θ (1 - θ) z * (Real.log c - 1) +
          θ * (gW true θ (1 - θ) z * (((m : ℝ) + 1) * θ / (gT true z + 1))) +
          (1 - θ) * (gW false (1 - θ) θ z * (((m : ℝ) + 1) * (1 - θ) / (gT false z + 1)))) :=
        Finset.sum_le_sum (fun z _ => hterm z)
    _ = (Real.log c - 1) + θ * (∑ z : Fin m → Bool,
            gW true θ (1 - θ) z * (((m : ℝ) + 1) * θ / (gT true z + 1))) +
          (1 - θ) * (∑ z : Fin m → Bool,
            gW false (1 - θ) θ z * (((m : ℝ) + 1) * (1 - θ) / (gT false z + 1))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          ← Finset.mul_sum, hsum]
        ring
    _ ≤ Real.log c := by nlinarith [mul_le_mul_of_nonneg_left k1 h0, mul_le_mul_of_nonneg_left k2 h1']

private lemma risk_nonneg (m : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ laplaceRisk m θ := by
  obtain ⟨h0, h1⟩ := hθ
  have h1' : 0 ≤ 1 - θ := by linarith
  unfold laplaceRisk
  apply Finset.sum_nonneg
  intro z _
  rw [coinWeight_eq]
  apply mul_nonneg (gW_nonneg true h0 h1' z)
  have hS : (∑ i, if z i then (1 : ℝ) else 0) = gT true z := by simp [gT]
  rw [hS]
  have hT := gT_add z
  have hTn := gT_nonneg true z
  have hFn := gT_nonneg false z
  have ha : 0 < (gT true z + 1) / ((m : ℝ) + 2) := by positivity
  have hb : 0 < 1 - (gT true z + 1) / ((m : ℝ) + 2) := by
    have : 1 - (gT true z + 1) / ((m : ℝ) + 2) = (gT false z + 1) / ((m : ℝ) + 2) := by
      field_simp; linarith
    rw [this]; positivity
  unfold klBern
  have t1 := term_ge h0 ha
  have t2 := term_ge h1' hb
  linarith

private lemma risk_meas (m : ℕ) : Measurable (laplaceRisk m) := by
  unfold laplaceRisk klBern coinWeight
  refine Finset.measurable_sum _ (fun z _ => ?_)
  refine Measurable.mul ?_ ?_
  · refine Finset.measurable_prod _ (fun i _ => ?_)
    split_ifs
    · exact measurable_id
    · exact measurable_const.sub measurable_id
  · refine Measurable.add ?_ ?_
    · exact measurable_id.mul (Real.measurable_log.comp (measurable_id.div_const _))
    · exact (measurable_const.sub measurable_id).mul
        (Real.measurable_log.comp ((measurable_const.sub measurable_id).div_const _))

theorem solution (m : ℕ) :
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, laplaceRisk m θ ≤ Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1))) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ θ ∂μ, θ ∈ Set.Icc (0 : ℝ) 1) →
      Integrable (laplaceRisk m) μ ∧
        ∫ θ, laplaceRisk m θ ∂μ ≤ Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1))) := by
  refine ⟨risk_le m, ?_⟩
  intro μ _ hμ
  have hint : Integrable (laplaceRisk m) μ := by
    refine Integrable.of_bound (risk_meas m).aestronglyMeasurable
      (Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1))) ?_
    filter_upwards [hμ] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (risk_nonneg m θ hθ)]
    exact risk_le m θ hθ
  refine ⟨hint, ?_⟩
  calc ∫ θ, laplaceRisk m θ ∂μ ≤ ∫ _θ, Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)) ∂μ := by
        apply integral_mono_ae hint (integrable_const _)
        filter_upwards [hμ] with θ hθ using risk_le m θ hθ
    _ = _ := by simp
