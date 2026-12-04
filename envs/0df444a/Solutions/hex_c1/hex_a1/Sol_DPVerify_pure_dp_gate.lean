-- Prove2me | solution 1 for DPVerify.pure_dp_gate
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:53:59.330584+00:00
-- url     : https://prove2.me/submissions/da7d00b2-c76c-49ca-b6c6-9b6e6fda5fd2

import Mathlib
import Definitions.hex_6d.hex_88.Def_DPVerify_gate


open DPVerify

theorem solution (ε κ u p q p' q' : ℝ) (hε : 0 ≤ ε) (hκ : 0 < κ) (hu : 0 < u)
    (hq : 0 ≤ q) (hqp : q ≤ p)
    (hq'l : Real.exp (-ε) * q ≤ q') (hq'u : q' ≤ Real.exp ε * q)
    (hr'l : Real.exp (-ε) * (p - q) ≤ p' - q') (hr'u : p' - q' ≤ Real.exp ε * (p - q)) :
    (q' / p' ≤ Real.exp (2 * ε) * (q / p) ∧
      1 - q' / p' ≤ Real.exp (2 * ε) * (1 - q / p)) ∧
    (gate κ p' u ≤ Real.exp (2 * ε) * gate κ p u ∧
      1 - gate κ p' u ≤ Real.exp (2 * ε) * (1 - gate κ p u)) ∧
    (∀ y : ℝ, Real.exp (2 * ε) / (y ^ 2 + Real.exp (2 * ε)) ≤
        Real.exp (2 * ε) * (1 / (y ^ 2 + 1)) ∧
      Real.exp (-2 * ε) * (1 / (y ^ 2 + 1)) ≤
        Real.exp (-2 * ε) / (y ^ 2 + Real.exp (-2 * ε))) ∧
    (gate κ p' u * (q' / p') ≤ Real.exp (4 * ε) * (gate κ p u * (q / p)) ∧
      1 - gate κ p' u * (q' / p') ≤ Real.exp (4 * ε) * (1 - gate κ p u * (q / p))) := by
  set E := Real.exp ε with hEdef
  have hE0 : 0 < E := Real.exp_pos ε
  have hE1 : 1 ≤ E := Real.one_le_exp hε
  have hEi : Real.exp (-ε) * E = 1 := by rw [hEdef, ← Real.exp_add]; simp
  have h2 : Real.exp (2 * ε) = E ^ 2 := by rw [hEdef, ← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp (4 * ε) = E ^ 2 * E ^ 2 := by
    rw [hEdef, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num; ring_nf
  -- lower bounds without the inverse
  have hql : q ≤ E * q' := by nlinarith [mul_le_mul_of_nonneg_left hq'l hE0.le]
  have hrl : p - q ≤ E * (p' - q') := by nlinarith [mul_le_mul_of_nonneg_left hr'l hE0.le]
  have hq'0 : 0 ≤ q' := by nlinarith
  have hr'0 : 0 ≤ p' - q' := by nlinarith
  have hp'0 : 0 ≤ p' := by linarith
  have hpl : p ≤ E * p' := by linarith
  have hpu : p' ≤ E * p := by linarith
  have hF1 : 1 ≤ E ^ 2 := one_le_pow₀ hE1
  -- the accept/reject bit
  have hb : q' / p' ≤ E ^ 2 * (q / p) ∧ 1 - q' / p' ≤ E ^ 2 * (1 - q / p) := by
    rcases eq_or_lt_of_le (hq.trans hqp) with hp | hp
    · have hq0 : q = 0 := by linarith
      have hq'0' : q' = 0 := by nlinarith
      have hp'0' : p' = 0 := by nlinarith
      subst hq0 hq'0' hp'0'
      rw [← hp]; simp only [div_zero, sub_zero, mul_zero, mul_one]; exact ⟨le_refl _, hF1⟩
    · have hp' : 0 < p' := by nlinarith
      constructor
      · rw [mul_div_assoc', div_le_div_iff₀ hp' hp]
        nlinarith [mul_le_mul hq'u hpl hp.le (by positivity : 0 ≤ E * q)]
      · have e1 : 1 - q' / p' = (p' - q') / p' := by field_simp
        have e2 : 1 - q / p = (p - q) / p := by field_simp
        rw [e1, e2, mul_div_assoc', div_le_div_iff₀ hp' hp]
        nlinarith [mul_le_mul hr'u hpl hp.le (by nlinarith : 0 ≤ E * (p - q))]
  have hb0 : 0 ≤ q' / p' := div_nonneg hq'0 hp'0
  have hb1 : q' / p' ≤ 1 := div_le_one_of_le₀ (by linarith) hp'0
  -- the gate
  have key1 : ∀ A B U : ℝ, 0 < U → 0 ≤ A → 0 ≤ B → A ≤ E ^ 2 * B →
      A / (U + A) ≤ E ^ 2 * (B / (U + B)) := by
    intro A B U hU hA hB h
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h hU.le, mul_le_mul_of_nonneg_left hF1 (mul_nonneg hA hB)]
  have key2 : ∀ A B U : ℝ, 0 < U → 0 ≤ A → 0 ≤ B → B ≤ E ^ 2 * A →
      1 - A / (U + A) ≤ E ^ 2 * (1 - B / (U + B)) := by
    intro A B U hU hA hB h
    have e1 : 1 - A / (U + A) = U / (U + A) := by field_simp; ring
    have e2 : 1 - B / (U + B) = U / (U + B) := by field_simp; ring
    rw [e1, e2, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h hU.le, mul_le_mul_of_nonneg_left hF1 (mul_nonneg hU.le hU.le)]
  have hA : κ ^ 2 * p' ^ 2 ≤ E ^ 2 * (κ ^ 2 * p ^ 2) := by
    have := pow_le_pow_left₀ hp'0 hpu 2
    rw [mul_pow] at this
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg κ)]
  have hB : κ ^ 2 * p ^ 2 ≤ E ^ 2 * (κ ^ 2 * p' ^ 2) := by
    have := pow_le_pow_left₀ (hq.trans hqp) hpl 2
    rw [mul_pow] at this
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg κ)]
  have hu2 : 0 < u ^ 2 := by positivity
  have hG := key1 _ _ _ hu2 (by positivity) (by positivity) hA
  have hG' := key2 _ _ _ hu2 (by positivity) (by positivity) hB
  have hG0 : 0 ≤ gate κ p' u := by unfold gate; positivity
  have hGp0 : 0 ≤ gate κ p u := by unfold gate; positivity
  have hGp1 : gate κ p u ≤ 1 := by
    unfold gate; exact div_le_one_of_le₀ (by linarith) (by positivity)
  change gate κ p' u ≤ E ^ 2 * gate κ p u at hG
  change 1 - gate κ p' u ≤ E ^ 2 * (1 - gate κ p u) at hG'
  rw [h2, h4]
  refine ⟨hb, ⟨hG, hG'⟩, fun y => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · rw [mul_one_div]
    have hm : Real.exp (-2 * ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · have := mul_le_mul hG hb.1 hb0 (by positivity)
    linarith only [this]
  · have h5 := mul_le_mul hG hb.2 (by linarith) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hF1
      (mul_nonneg (sq_nonneg E) (by linarith : 0 ≤ 1 - gate κ p u))
    clear_value E
    generalize gate κ p' u = x' at *
    generalize gate κ p u = x at *
    generalize q' / p' = b' at *
    generalize q / p = b at *
    linarith only [h5, h3, hG']
