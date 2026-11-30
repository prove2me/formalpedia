-- Prove2me | solution 1 for IQPForrelation832.SingleQuery.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-30T09:01:42.48638+00:00
-- url     : https://prove2.me/submissions/370edd5a-43ea-496a-bc11-ce5eda390261

import Definitions.hex_b5.hex_2f.Def_IQPForrelation832_SingleQuery_Programs
namespace IQPForrelation832.SingleQuery

open Complex in
lemma iq_par (w : ℕ) : ((if Odd w then (-1:ℝ)^(w.choose 2) else 0) = (I^w).im) ∧
    ((if Even w then (-1:ℝ)^(w.choose 2) else 0) = (I^w).re) := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases (show w < 4 ∨ 4 ≤ w by omega) with h | h
    · interval_cases w <;> simp [pow_succ, Nat.choose] <;> norm_num [Nat.choose]
    · obtain ⟨v, rfl⟩ : ∃ v, w = v + 4 := ⟨w - 4, by omega⟩
      have hv := ih v (by omega)
      have hc : (v+4).choose 2 = v.choose 2 + 2*(2*v+3) := by
        simp [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      have hI : I^(v+4) = I^v := by rw [pow_add, I_pow_four, mul_one]
      have ho : Odd (v+4) ↔ Odd v := by
        rw [show v + 4 = v + 2*2 by ring]; simp [Nat.odd_add_one, parity_simps]
      have he : Even (v+4) ↔ Even v := by
        rw [show v + 4 = v + 2*2 by ring]; simp [parity_simps]
      rw [hc, hI, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      simp only [ho, he]; exact hv

lemma iq_sq {n : ℕ} (a : Fin n → ℕ) (ha1 : ∀ i, a i * a i = a i) :
    2 * (∑ i, ∑ j, if i < j then a i * a j else 0) + ∑ i, a i = (∑ i, a i) * (∑ i, a i) := by
  rw [Finset.sum_mul_sum]
  have h1 : ∀ i j, a i * a j = (if i < j then a i * a j else 0) +
      (if j < i then a j * a i else 0) + (if i = j then a j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp [ha1]
    · simp [h, h.ne', not_lt.2 h.le, mul_comm]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then a j * a i else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma iq_Q {n : ℕ} (y : Cube n) :
    (-1:ℝ)^(Q y).val = (-1:ℝ)^((weight y).choose 2) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℕ, a = fun i => (y i).val := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ∑ i, ∑ j, if i < j then a i * a j else 0 := ⟨_, rfl⟩
  have hQ : Q y = (S : ZMod 2) := by
    simp only [Q, hS, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [ha]
  have ha1 : ∀ i, a i * a i = a i := by
    intro i
    have : a i < 2 := by rw [ha]; exact (y i).val_lt
    interval_cases (a i) <;> simp
  have hw : weight y = ∑ i, a i := by rw [ha]; rfl
  have key : 2 * S + weight y = weight y * weight y := by
    rw [hw, hS]; exact iq_sq a ha1
  have hc : (weight y).choose 2 = S := by
    rw [Nat.choose_two_right]
    have : weight y * (weight y - 1) = weight y * weight y - weight y := by
      rw [Nat.mul_sub_one]
    rw [this]; omega
  rw [hQ, ZMod.val_natCast, hc]
  conv_rhs => rw [← Nat.div_add_mod S 2, pow_add, pow_mul]
  simp

open Complex in
lemma iq_neg (a b : ZMod 2) : (-1:ℂ)^(a+b).val = (-1)^a.val * (-1)^b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 2, pow_add, pow_mul]
  simp

lemma iq_chi_sum {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ZMod 2) :
    (-1:ℂ)^((∑ k ∈ s, f k).val) = ∏ k ∈ s, (-1:ℂ)^(f k).val := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, iq_neg, ih]

lemma iq_sqrt (n : ℕ) : Real.sqrt ((2:ℝ)^n) = Real.sqrt 2 ^ n := by
  rw [show (2:ℝ)^n = (Real.sqrt 2 ^ n)^2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]]
  exact Real.sqrt_sq (by positivity)

open Complex in
lemma iq_factor (a : ZMod 2) : ∑ b : ZMod 2, (-1:ℂ)^((a * b).val) * I^(b.val) =
    ((Real.sqrt 2 : ℝ) : ℂ) * exp (((Real.pi/4*(1 - 2*(a.val:ℝ))) : ℝ) * I) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  have e : ∀ t : ℝ, exp ((t:ℂ) * I) = ((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * I := by
    intro t; rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rw [hu, Finset.sum_pair (by decide), e]
  rcases ha with rfl | rfl
  · simp only [zero_mul, ZMod.val_zero, ZMod.val_one, pow_zero, Nat.cast_zero, mul_zero, sub_zero,
      mul_one, pow_one, one_mul]
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    apply Complex.ext <;> simp <;> nlinarith
  · simp only [one_mul, mul_zero, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, Nat.cast_one]
    rw [show Real.pi / 4 * (1 - 2 * 1) = -(Real.pi/4) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    apply Complex.ext <;> simp <;> nlinarith

open Complex in
lemma iq_csum {n : ℕ} (x : Cube n) :
    ∑ y : Cube n, ((character x y : ℝ) : ℂ) * I^(weight y) =
      ((Real.sqrt 2 ^ n : ℝ) : ℂ) *
        exp (((Real.pi/4 * ((n:ℝ) - 2*(weight x:ℝ))) : ℝ) * I) := by
  have step1 : ∀ y : Cube n, ((character x y : ℝ) : ℂ) * I^(weight y) =
      ∏ k, ((-1:ℂ)^((x k * y k).val) * I^((y k).val)) := by
    intro y
    rw [Finset.prod_mul_distrib, ← iq_chi_sum, Finset.prod_pow_eq_pow_sum]
    simp [character, dot, ExtremalForrelation.Nonadaptive.dot, weight]
  rw [Finset.sum_congr rfl fun y _ => step1 y]
  rw [← Fintype.prod_sum (fun k b => (-1:ℂ)^((x k * b).val) * I^(b.val))]
  rw [Finset.prod_congr rfl fun k _ => iq_factor (x k), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum,
    ← Finset.sum_mul]
  push_cast
  congr 2
  simp only [weight, Nat.cast_sum, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_one]
  push_cast
  simp [Finset.mul_sum]
  ring

open Complex in
theorem lemma_1' (n : ℕ) :
    (∀ x : Cube n, realFourier sigmaOdd x =
      Real.sqrt 2 * Real.sin (Real.pi / 4 * ((n : ℝ) - 2*(weight x : ℝ)))) ∧
    (Odd n → ∀ x : Cube n, |realFourier sigmaOdd x| = 1) := by
  have P1 : ∀ x : Cube n, realFourier sigmaOdd x =
      Real.sqrt 2 * Real.sin (Real.pi / 4 * ((n : ℝ) - 2*(weight x : ℝ))) := by
    intro x
    have hσ : ∀ y : Cube n, sigmaOdd y = Real.sqrt 2 * (I^(weight y)).im := by
      intro y; rw [sigmaOdd, iq_Q, ← (iq_par _).1]; split_ifs <;> simp
    have hs : ∑ y, character x y * sigmaOdd y =
        Real.sqrt 2 * (∑ y : Cube n, ((character x y : ℝ) : ℂ) * I^(weight y)).im := by
      rw [Complex.im_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hσ, Complex.im_ofReal_mul]; ring
    have hp : (0:ℝ) < Real.sqrt 2 ^ n := by positivity
    rw [realFourier, hs, iq_csum, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, iq_sqrt]
    field_simp
  refine ⟨P1, fun hn x => ?_⟩
  rw [P1 x]
  set θ := Real.pi / 4 * ((n : ℝ) - 2*(weight x : ℝ))
  have hcos : Real.cos (2*θ) = 0 := by
    rw [Real.cos_eq_zero_iff]
    obtain ⟨k, hk⟩ := hn
    refine ⟨(k : ℤ) - (weight x : ℤ), ?_⟩
    simp only [θ, hk]; push_cast; ring
  have h2 : 2 * Real.sin θ ^ 2 = 1 := by
    rw [Real.cos_two_mul] at hcos; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsq : (Real.sqrt 2 * Real.sin θ)^2 = 1 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  have ha := abs_nonneg (Real.sqrt 2 * Real.sin θ)
  have : |Real.sqrt 2 * Real.sin θ|^2 = 1 := by rw [sq_abs]; exact hsq
  nlinarith

end IQPForrelation832.SingleQuery

open IQPForrelation832.SingleQuery

theorem solution (n : ℕ) :
    (∀ x : Cube n, realFourier sigmaOdd x =
      Real.sqrt 2 * Real.sin (Real.pi / 4 * ((n : ℝ) - 2*(weight x : ℝ)))) ∧
    (Odd n → ∀ x : Cube n, |realFourier sigmaOdd x| = 1) := lemma_1' n
