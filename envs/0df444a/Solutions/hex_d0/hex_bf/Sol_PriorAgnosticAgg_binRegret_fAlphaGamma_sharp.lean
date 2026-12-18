-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_fAlphaGamma_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:46:57.754331+00:00
-- url     : https://prove2.me/submissions/1bc26f0d-fc0e-43d5-bf86-5d597cfe4dcb

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg

lemma rpow_frac_pow (x : ℝ) (hx : 0 < x) (p q : ℕ) (hq : 0 < q) :
    (x ^ ((p : ℝ) / q)) ^ q = x ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]

lemma rpow_lb_gen (a b c d p q : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (h : c ^ q * b ^ p ≤ a ^ p * d ^ q) : (c : ℝ) / d ≤ ((a : ℝ) / b) ^ ((p : ℝ) / q) := by
  have hx : (0:ℝ) < (a:ℝ) / b := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hx.le _) hq.ne', rpow_frac_pow _ hx p q hq,
    div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

lemma rpow_ub_gen (a b c d p q : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (h : a ^ p * d ^ q ≤ c ^ q * b ^ p) : ((a : ℝ) / b) ^ ((p : ℝ) / q) ≤ (c : ℝ) / d := by
  have hx : (0:ℝ) < (a:ℝ) / b := by positivity
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hx.le _) (by positivity) hq.ne', rpow_frac_pow _ hx p q hq,
    div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

lemma fAG_int (α γ μ x₁ x₂ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (h10 : 0 < x₁) (h11 : x₁ < 1)
    (h20 : 0 < x₂) (h21 : x₂ < 1) :
    fAlphaGamma α γ μ x₁ x₂ = 1 / (1 + (μ / (1 - μ)) ^ γ * ((1 - x₁) / x₁) ^ α * ((1 - x₂) / x₂) ^ α) := by
  unfold fAlphaGamma
  rw [if_neg (by linarith), if_neg (by linarith), if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith),
    if_neg (by rintro (h | h) <;> linarith), if_neg (by rintro (h | h) <;> linarith)]

theorem sharp53_main : 0.022762 ≤ binRegret (fAlphaGamma 0.656089 0.498268 ((1 - 627/1000) * 0 + 627/1000 * (7957/10000)))
    0 (7957/10000) (627/1000) 0 (103/125) 0 (103/125) := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  rw [fAG_int _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fAG_int _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fAG_int _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fAG_int _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [show (4989039 / 10000000 : ℝ) / (1 - 4989039 / 10000000) = 4989039 / 5010961 by norm_num,
    show (1 - 7957 / 10000 : ℝ) / (7957 / 10000) = 2043 / 7957 by norm_num,
    show (1 - 54879429 / 302095000 : ℝ) / (54879429 / 302095000) = 247215571 / 54879429 by norm_num]
  -- exponent brackets
  have eα1 : (2419 / 3687 : ℝ) ≤ 656089 / 1000000 := by norm_num
  have eα2 : (656089 / 1000000 : ℝ) ≤ 765 / 1166 := by norm_num
  have eγ1 : (863 / 1732 : ℝ) ≤ 124567 / 250000 := by norm_num
  have eγ2 : (124567 / 250000 : ℝ) ≤ 1870 / 3753 := by norm_num
  have hG0 : (9978177745 / 10000000000 : ℝ) ≤ (4989039 / 5010961 : ℝ) ^ ((124567 / 250000 : ℝ)) := by
    have h := rpow_lb_gen 4989039 5010961 9978177745 10000000000 1870 3753 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) eγ2)
  have hG1 : (4989039 / 5010961 : ℝ) ^ ((124567 / 250000 : ℝ)) ≤ (9978177753 / 10000000000 : ℝ) := by
    have h := rpow_ub_gen 4989039 5010961 9978177753 10000000000 863 1732 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at h
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) eγ1).trans h
  have hA0 : (4098187292 / 10000000000 : ℝ) ≤ (2043 / 7957 : ℝ) ^ ((656089 / 1000000 : ℝ)) := by
    have h := rpow_lb_gen 2043 7957 4098187292 10000000000 765 1166 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) eα2)
  have hA1 : (2043 / 7957 : ℝ) ^ ((656089 / 1000000 : ℝ)) ≤ (4098188589 / 10000000000 : ℝ) := by
    have h := rpow_ub_gen 2043 7957 4098188589 10000000000 2419 3687 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at h
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) eα1).trans h
  have hC0 : (26844987293 / 10000000000 : ℝ) ≤ (247215571 / 54879429 : ℝ) ^ ((656089 / 1000000 : ℝ)) := by
    have h := rpow_lb_gen 247215571 54879429 26844987293 10000000000 2419 3687 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) eα1)
  have hC1 : (247215571 / 54879429 : ℝ) ^ ((656089 / 1000000 : ℝ)) ≤ (26844996693 / 10000000000 : ℝ) := by
    have h := rpow_ub_gen 247215571 54879429 26844996693 10000000000 765 1166 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at h
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) eα2).trans h
  generalize (4989039 / 5010961 : ℝ) ^ ((124567 / 250000 : ℝ)) = G at hG0 hG1 ⊢
  generalize (2043 / 7957 : ℝ) ^ ((656089 / 1000000 : ℝ)) = A at hA0 hA1 ⊢
  generalize (247215571 / 54879429 : ℝ) ^ ((656089 / 1000000 : ℝ)) = C at hC0 hC1 ⊢
  have hG : 0 < G := lt_of_lt_of_le (by norm_num) hG0
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) hA0
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) hC0
  have t1 : 1 / (1 + (9978177753 / 10000000000 : ℝ) * (4098188589 / 10000000000 : ℝ) * (4098188589 / 10000000000 : ℝ)) ≤ 1 / (1 + G * A * A) := by gcongr
  have t1' : (1 / (1 + (9978177753 / 10000000000 : ℝ) * (4098188589 / 10000000000 : ℝ) * (4098188589 / 10000000000 : ℝ)) - 7957 / 10000) ^ 2 ≤ (1 / (1 + G * A * A) - 7957 / 10000) ^ 2 := by
    have : 0 ≤ 1 / (1 + (9978177753 / 10000000000 : ℝ) * (4098188589 / 10000000000 : ℝ) * (4098188589 / 10000000000 : ℝ)) - 7957 / 10000 := by norm_num
    nlinarith
  have t2 : 1 / (1 + G * A * C) ≤ 1 / (1 + (9978177745 / 10000000000 : ℝ) * (4098187292 / 10000000000 : ℝ) * (26844987293 / 10000000000 : ℝ)) := by gcongr
  have t2' : (1 / (1 + (9978177745 / 10000000000 : ℝ) * (4098187292 / 10000000000 : ℝ) * (26844987293 / 10000000000 : ℝ)) - 7957 / 10000) ^ 2 ≤ (1 / (1 + G * A * C) - 7957 / 10000) ^ 2 := by
    have : 1 / (1 + (9978177745 / 10000000000 : ℝ) * (4098187292 / 10000000000 : ℝ) * (26844987293 / 10000000000 : ℝ)) - 7957 / 10000 ≤ 0 := by norm_num
    nlinarith
  have t3 : 1 / (1 + G * C * A) ≤ 1 / (1 + (9978177745 / 10000000000 : ℝ) * (26844987293 / 10000000000 : ℝ) * (4098187292 / 10000000000 : ℝ)) := by gcongr
  have t3' : (1 / (1 + (9978177745 / 10000000000 : ℝ) * (26844987293 / 10000000000 : ℝ) * (4098187292 / 10000000000 : ℝ)) - 7957 / 10000) ^ 2 ≤ (1 / (1 + G * C * A) - 7957 / 10000) ^ 2 := by
    have : 1 / (1 + (9978177745 / 10000000000 : ℝ) * (26844987293 / 10000000000 : ℝ) * (4098187292 / 10000000000 : ℝ)) - 7957 / 10000 ≤ 0 := by norm_num
    nlinarith
  have t4 : 1 / (1 + (9978177753 / 10000000000 : ℝ) * (26844996693 / 10000000000 : ℝ) * (26844996693 / 10000000000 : ℝ)) ≤ 1 / (1 + G * C * C) := by gcongr
  have t4' : (1 / (1 + (9978177753 / 10000000000 : ℝ) * (26844996693 / 10000000000 : ℝ) * (26844996693 / 10000000000 : ℝ)) - 603673719 / 15328982500) ^ 2 ≤ (1 / (1 + G * C * C) - 603673719 / 15328982500) ^ 2 := by
    have : 0 ≤ 1 / (1 + (9978177753 / 10000000000 : ℝ) * (26844996693 / 10000000000 : ℝ) * (26844996693 / 10000000000 : ℝ)) - 603673719 / 15328982500 := by norm_num
    nlinarith
  have key : (11381 / 500000 : ℝ) ≤ 6651843 / 15625000 * (1 / (1 + (9978177753 / 10000000000 : ℝ) * (4098188589 / 10000000000 : ℝ) * (4098188589 / 10000000000 : ℝ)) - 7957 / 10000) ^ 2
      + 710391 / 7812500 * (1 / (1 + (9978177745 / 10000000000 : ℝ) * (4098187292 / 10000000000 : ℝ) * (26844987293 / 10000000000 : ℝ)) - 7957 / 10000) ^ 2
      + (710391 / 7812500 * (1 / (1 + (9978177745 / 10000000000 : ℝ) * (26844987293 / 10000000000 : ℝ) * (4098187292 / 10000000000 : ℝ)) - 7957 / 10000) ^ 2
      + 6131593 / 15625000 * (1 / (1 + (9978177753 / 10000000000 : ℝ) * (26844996693 / 10000000000 : ℝ) * (26844996693 / 10000000000 : ℝ)) - 603673719 / 15328982500) ^ 2) := by
    norm_num
  linarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    0.022762 ≤ binRegret (fAlphaGamma 0.656089 0.498268 ((1 - 627/1000) * 0 + 627/1000 * (7957/10000)))
      0 (7957/10000) (627/1000) 0 (103/125) 0 (103/125) :=
  sharp53_main
