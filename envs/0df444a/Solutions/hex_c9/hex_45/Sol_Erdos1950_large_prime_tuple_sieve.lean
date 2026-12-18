-- Prove2me | solution 1 for Erdos1950.large_prime_tuple_sieve
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T08:55:04.373909+00:00
-- url     : https://prove2.me/submissions/d06cabfb-393a-480e-a49d-95b632f01cf5

import Mathlib

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Erdos1950Proof

/-! ### Section 1: Elementary Algebraic & Harmonic Bounds -/

private lemma one_add_pow_le_two_pow_mul (j : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) ^ j ≤ 1 + ((2 : ℝ) ^ j - 1) * u := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1u : 0 ≤ 1 + u := by linarith
    have hu2 : u ^ 2 ≤ u := by nlinarith
    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    calc
      (1 + u) ^ (j + 1) = (1 + u) ^ j * (1 + u) := pow_succ _ _
      _ ≤ (1 + ((2 : ℝ) ^ j - 1) * u) * (1 + u) :=
        mul_le_mul_of_nonneg_right ih h1u
      _ = 1 + (2 : ℝ) ^ j * u + ((2 : ℝ) ^ j - 1) * u ^ 2 := by ring
      _ ≤ 1 + (2 : ℝ) ^ j * u + ((2 : ℝ) ^ j - 1) * u := by
        have hnn : 0 ≤ (2 : ℝ) ^ j - 1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hu2 hnn]
      _ = 1 + ((2 : ℝ) ^ (j + 1) - 1) * u := by
        rw [pow_succ]
        ring

private lemma inv_one_sub_inv_pow_le (k p : ℕ) (hp : 2 ≤ p) :
    (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ k ≤ 1 + (2 : ℝ) ^ (k + 1) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h_eq : (1 - (1 : ℝ) / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
    field_simp
    ring
  rw [h_eq]
  have hu0 : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
  have hu1 : 1 / ((p : ℝ) - 1) ≤ 1 := by
    rw [div_le_iff₀ hp1_pos]
    linarith
  have hu_bound : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
    rw [div_le_div_iff₀ hp1_pos hp_pos]
    linarith
  have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  calc
    (1 + 1 / ((p : ℝ) - 1)) ^ k ≤ 1 + ((2 : ℝ) ^ k - 1) * (1 / ((p : ℝ) - 1)) :=
      one_add_pow_le_two_pow_mul k hu0 hu1
    _ ≤ 1 + ((2 : ℝ) ^ k - 1) * (2 / (p : ℝ)) := by
      gcongr
    _ ≤ 1 + (2 : ℝ) ^ k * (2 / (p : ℝ)) := by
      have : (0 : ℝ) ≤ 2 / (p : ℝ) := by positivity
      nlinarith
    _ = 1 + (2 : ℝ) ^ (k + 1) / (p : ℝ) := by
      rw [pow_succ]
      ring

private lemma inv_one_sub_inv_pow_le_two_pow (k p : ℕ) (hp : 2 ≤ p) :
    (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ k ≤ (2 : ℝ) ^ k := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp_pos (by norm_num)]
    linarith
  have h2 : (1 : ℝ) / 2 ≤ 1 - (1 : ℝ) / (p : ℝ) := by linarith
  have h3 : (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤ 2 := by
    have hpos : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by linarith
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith
  have hnn : 0 ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    have hpos : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by linarith
    positivity
  exact pow_le_pow_left₀ hnn h3 k

private lemma one_le_inv_one_sub_inv_pow (k p : ℕ) (hp : 2 ≤ p) :
    (1 : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ k := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have h1 : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
    have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_iff₀ hp_pos]; linarith
    linarith
  have h2 : 1 - (1 : ℝ) / (p : ℝ) ≤ 1 := by
    have : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
    linarith
  have h3 : (1 : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    rw [le_inv_comm₀ zero_lt_one h1]
    linarith
  exact one_le_pow₀ h3

private lemma one_sub_mul_le_pow_real (j : ℕ) {t : ℝ} (ht1 : t ≤ 1) :
    1 - (j : ℝ) * t ≤ (1 - t) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    have h1t : 0 ≤ 1 - t := by linarith
    have hjt2 : 0 ≤ (j : ℝ) * t ^ 2 := mul_nonneg (Nat.cast_nonneg j) (sq_nonneg t)
    calc
      1 - ((j : ℝ) + 1) * t ≤ (1 - (j : ℝ) * t) * (1 - t) := by nlinarith
      _ ≤ (1 - t) ^ j * (1 - t) := mul_le_mul_of_nonneg_right ih h1t
      _ = (1 - t) ^ (j + 1) := (pow_succ _ _).symm

private lemma inv_one_sub_inv_pow_sub_one_le (k p : ℕ) (hk : 1 ≤ k) (hkp : k < p) :
    (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ k - 1 ≤ (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := lt_of_le_of_lt (Nat.zero_le k) hkp
    positivity
  have hkp_r : (k : ℝ) < (p : ℝ) := by exact_mod_cast hkp
  have hpk_pos : (0 : ℝ) < (p : ℝ) - (k : ℝ) := by linarith
  have ht1 : (1 : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hp_pos]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h_bern : 1 - (k : ℝ) * ((1 : ℝ) / (p : ℝ)) ≤ (1 - (1 : ℝ) / (p : ℝ)) ^ k :=
    one_sub_mul_le_pow_real k ht1
  have h_lhs_pos : 0 < 1 - (k : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
    have : 1 - (k : ℝ) * ((1 : ℝ) / (p : ℝ)) = ((p : ℝ) - (k : ℝ)) / (p : ℝ) := by
      field_simp
    rw [this]
    positivity
  have h_inv : ((1 - (1 : ℝ) / (p : ℝ)) ^ k)⁻¹ ≤ (1 - (k : ℝ) * ((1 : ℝ) / (p : ℝ)))⁻¹ :=
    inv_anti₀ h_lhs_pos h_bern
  rw [← inv_pow] at h_inv
  have h_rhs : (1 - (k : ℝ) * ((1 : ℝ) / (p : ℝ)))⁻¹ - 1 = (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
    have hne : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hpk_ne : (p : ℝ) - (k : ℝ) ≠ 0 := hpk_pos.ne'
    field_simp
    ring
  linarith

private lemma geom_sum_inv_le (p R : ℕ) (hp : 2 ≤ p) :
    ∑ e ∈ Finset.range (R + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hr_nn : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
  have hsub_pos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
    have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_iff₀ hp_pos]; linarith
    linarith
  have h_id : (∑ e ∈ Finset.range (R + 1), ((1 : ℝ) / (p : ℝ)) ^ e) * (1 - (1 : ℝ) / (p : ℝ)) =
      1 - ((1 : ℝ) / (p : ℝ)) ^ (R + 1) := by
    have := geom_sum_mul ((1 : ℝ) / (p : ℝ)) (R + 1)
    linarith
  have h_le1 : (∑ e ∈ Finset.range (R + 1), ((1 : ℝ) / (p : ℝ)) ^ e) *
      (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 := by
    rw [h_id]
    have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (R + 1) := pow_nonneg hr_nn _
    linarith
  rw [← le_div_iff₀ hsub_pos] at h_le1
  simpa only [one_div] using h_le1

private lemma oresme_harmonic_bound (q : ℕ) :
    1 + (q : ℝ) / 2 ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ q), (1 : ℝ) / (m : ℝ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h_union : Finset.Icc (1 : ℕ) (2 ^ (q + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ q) ∪ Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union]
      have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      have : 2 ^ (q + 1) = 2 ^ q + 2 ^ q := by rw [pow_succ]; omega
      omega
    have h_disj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ q))
        (Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1))) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2
      omega
    rw [h_union, Finset.sum_union h_disj]
    have h_tail : (1 : ℝ) / 2 ≤
        ∑ m ∈ Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1)), (1 : ℝ) / (m : ℝ) := by
      have h_card : (Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1))).card = 2 ^ q := by
        rw [Nat.card_Icc, pow_succ]
        omega
      calc
        (1 : ℝ) / 2 = ((2 ^ q : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ)) := by
          push_cast
          rw [pow_succ]
          have h2q : ((2 : ℝ) ^ q) ≠ 0 := by positivity
          field_simp
        _ = ∑ _m ∈ Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1)),
              ((1 : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ)) := by
          rw [Finset.sum_const, h_card, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1)), (1 : ℝ) / (m : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          simp only [Finset.mem_Icc] at hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by
            have : 0 < m := by omega
            positivity
          have hle : (m : ℝ) ≤ ((2 ^ (q + 1) : ℕ) : ℝ) := by exact_mod_cast hm.2
          exact one_div_le_one_div_of_le hm_pos hle
    push_cast
    linarith

private lemma sum_le_sum_of_inj_map {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (e : α → β) (g : β → ℝ)
    (h_maps : ∀ x ∈ s, e x ∈ t)
    (h_inj : ∀ x₁ ∈ s, ∀ x₂ ∈ s, e x₁ = e x₂ → x₁ = x₂)
    (h_nn : ∀ y ∈ t, 0 ≤ g y) :
    ∑ x ∈ s, g (e x) ≤ ∑ y ∈ t, g y := by
  have h_img : ∑ x ∈ s, g (e x) = ∑ y ∈ s.image e, g y :=
    (Finset.sum_image h_inj).symm
  rw [h_img]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y hy _ ↦ h_nn y hy)
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  exact h_maps x hx

/-! ### Section 2: Iterated Divisor Function `tauDiv` & Finite Euler Factorization -/

private noncomputable def tauDiv (k : ℕ) : ArithmeticFunction ℝ :=
  (((ζ : ArithmeticFunction ℕ) ^ k : ArithmeticFunction ℕ) : ArithmeticFunction ℝ).pdiv
    ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)

private lemma tauDiv_apply (k n : ℕ) :
    tauDiv k n = ((((ζ : ArithmeticFunction ℕ) ^ k) n : ℕ) : ℝ) / (n : ℝ) := rfl

private lemma tauDiv_isMultiplicative (k : ℕ) : (tauDiv k).IsMultiplicative := by
  unfold tauDiv
  exact (ArithmeticFunction.isMultiplicative_zeta.pow.natCast).pdiv
    ArithmeticFunction.isMultiplicative_id.natCast

private lemma tauDiv_nonneg (k n : ℕ) : 0 ≤ tauDiv k n := by
  rw [tauDiv_apply]
  positivity

private lemma tauDiv_one (k : ℕ) : tauDiv k 1 = 1 :=
  (tauDiv_isMultiplicative k).map_one

private lemma harmonic_pow_le_sum_tauDiv (j M : ℕ) (_hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc (1 : ℕ) M, (1 : ℝ) / (m : ℝ)) ^ j ≤
      ∑ n ∈ Finset.Icc (1 : ℕ) (M ^ j), tauDiv j n := by
  induction j with
  | zero =>
    simp [tauDiv_one]
  | succ j ih =>
    rw [pow_succ]
    have h_harm_nn : 0 ≤ ∑ m ∈ Finset.Icc (1 : ℕ) M, (1 : ℝ) / (m : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    calc
      (∑ m ∈ Finset.Icc (1 : ℕ) M, (1 : ℝ) / (m : ℝ)) ^ j *
          (∑ m ∈ Finset.Icc (1 : ℕ) M, (1 : ℝ) / (m : ℝ))
        ≤ (∑ a ∈ Finset.Icc (1 : ℕ) (M ^ j), tauDiv j a) *
            (∑ b ∈ Finset.Icc (1 : ℕ) M, (1 : ℝ) / (b : ℝ)) :=
          mul_le_mul_of_nonneg_right ih h_harm_nn
      _ = ∑ ab ∈ Finset.Icc (1 : ℕ) (M ^ j) ×ˢ Finset.Icc (1 : ℕ) M,
            ((((ζ : ArithmeticFunction ℕ) ^ j) ab.1 : ℕ) : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) := by
          rw [Finset.sum_mul, Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [tauDiv_apply]
          push_cast
          ring
      _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (M ^ (j + 1)), tauDiv (j + 1) n := by
          have h_maps : ∀ ab ∈ Finset.Icc (1 : ℕ) (M ^ j) ×ˢ Finset.Icc (1 : ℕ) M,
              ab.1 * ab.2 ∈ Finset.Icc (1 : ℕ) (M ^ (j + 1)) := by
            intro ab hab
            simp only [Finset.mem_product, Finset.mem_Icc] at hab ⊢
            refine ⟨Nat.mul_pos hab.1.1 hab.2.1, ?_⟩
            rw [pow_succ]
            exact Nat.mul_le_mul hab.1.2 hab.2.2
          rw [← Finset.sum_fiberwise_of_maps_to h_maps]
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have h_eq : ∑ ab ∈ (Finset.Icc (1 : ℕ) (M ^ j) ×ˢ Finset.Icc (1 : ℕ) M).filter
                (fun ab ↦ ab.1 * ab.2 = n),
                ((((ζ : ArithmeticFunction ℕ) ^ j) ab.1 : ℕ) : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) =
              (∑ ab ∈ (Finset.Icc (1 : ℕ) (M ^ j) ×ˢ Finset.Icc (1 : ℕ) M).filter
                (fun ab ↦ ab.1 * ab.2 = n),
                ((((ζ : ArithmeticFunction ℕ) ^ j) ab.1 : ℕ) : ℝ)) / (n : ℝ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun ab hab ↦ ?_
            rw [(Finset.mem_filter.mp hab).2]
          rw [h_eq, tauDiv_apply]
          gcongr
          norm_cast
          have h_inj : ∑ ab ∈ (Finset.Icc (1 : ℕ) (M ^ j) ×ˢ Finset.Icc (1 : ℕ) M).filter
                (fun ab ↦ ab.1 * ab.2 = n), ((ζ : ArithmeticFunction ℕ) ^ j) ab.1 ≤
              ∑ ab ∈ n.divisorsAntidiagonal, ((ζ : ArithmeticFunction ℕ) ^ j) ab.1 := by
            refine Finset.sum_le_sum_of_subset fun ab hab ↦ ?_
            simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hab ⊢
            exact ⟨hab.2, by omega⟩
          have h_conv : ∑ ab ∈ n.divisorsAntidiagonal, ((ζ : ArithmeticFunction ℕ) ^ j) ab.1 =
              ((ζ : ArithmeticFunction ℕ) ^ (j + 1)) n := by
            rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
            rw [← Nat.map_div_right_divisors, Finset.sum_map]
            rfl
          exact h_inj.trans_eq h_conv

private lemma sum_tauDiv_prime_pow_le (j p R : ℕ) (hp : p.Prime) :
    ∑ e ∈ Finset.range (R + 1), tauDiv j (p ^ e) ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ j := by
  induction j with
  | zero =>
    have h0 : ∑ e ∈ Finset.range (R + 1), tauDiv 0 (p ^ e) = tauDiv 0 (p ^ 0) := by
      rw [Finset.sum_eq_single 0]
      · intro e _ he0
        have hpe1 : p ^ e ≠ 1 := by
          have : 1 < p ^ e := Nat.one_lt_pow he0 hp.one_lt
          omega
        rw [tauDiv_apply, pow_zero, ArithmeticFunction.one_apply, if_neg hpe1]
        simp
      · simp
    rw [h0, pow_zero, tauDiv_one, pow_zero]
  | succ j ih =>
    have h_step : ∀ e : ℕ, tauDiv (j + 1) (p ^ e) =
        ∑ i ∈ Finset.range (e + 1), tauDiv j (p ^ i) * ((1 : ℝ) / (p : ℝ)) ^ (e - i) := by
      intro e
      rw [tauDiv_apply, pow_succ, ArithmeticFunction.mul_zeta_apply,
        Nat.sum_divisors_prime_pow hp]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range_succ_iff] at hi
      rw [tauDiv_apply]
      push_cast
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have h_pow : (p : ℝ) ^ e = (p : ℝ) ^ i * (p : ℝ) ^ (e - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi]
      rw [h_pow, one_div, inv_pow]
      field_simp
    simp_rw [h_step]
    have h_prod : ∑ e ∈ Finset.range (R + 1),
          ∑ i ∈ Finset.range (e + 1), tauDiv j (p ^ i) * ((1 : ℝ) / (p : ℝ)) ^ (e - i) ≤
        (∑ i ∈ Finset.range (R + 1), tauDiv j (p ^ i)) *
          (∑ m ∈ Finset.range (R + 1), ((1 : ℝ) / (p : ℝ)) ^ m) := by
      rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
      let emb : (Σ _e : ℕ, ℕ) → ℕ × ℕ := fun x ↦ (x.2, x.1 - x.2)
      let g : ℕ × ℕ → ℝ := fun y ↦ tauDiv j (p ^ y.1) * ((1 : ℝ) / (p : ℝ)) ^ y.2
      exact sum_le_sum_of_inj_map _ _ emb g
        (fun x hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range_succ_iff] at hx
          simp only [emb, Finset.mem_product, Finset.mem_range_succ_iff]
          omega)
        (fun x hx y hy hxy ↦ by
          rcases x with ⟨x1, x2⟩
          rcases y with ⟨y1, y2⟩
          simp only [Finset.mem_sigma, Finset.mem_range_succ_iff] at hx hy
          simp only [emb, Prod.mk.injEq] at hxy
          have h1 : x1 = y1 := by omega
          have h2 : x2 = y2 := hxy.1
          subst h1; subst h2; rfl)
        (fun _ _ ↦ by
          have : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
          exact mul_nonneg (tauDiv_nonneg _ _) (pow_nonneg this _))
    have h_geom := geom_sum_inv_le p R hp.two_le
    have h_nn2 : 0 ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ j := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_iff₀ hp_pos]; linarith
      have : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
      positivity
    have h_nn3 : 0 ≤ ∑ m ∈ Finset.range (R + 1), ((1 : ℝ) / (p : ℝ)) ^ m :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    calc
      ∑ e ∈ Finset.range (R + 1),
          ∑ i ∈ Finset.range (e + 1), tauDiv j (p ^ i) * ((1 : ℝ) / (p : ℝ)) ^ (e - i)
        ≤ (∑ i ∈ Finset.range (R + 1), tauDiv j (p ^ i)) *
            (∑ m ∈ Finset.range (R + 1), ((1 : ℝ) / (p : ℝ)) ^ m) := h_prod
      _ ≤ ((1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ j) * (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
          mul_le_mul ih h_geom h_nn3 h_nn2
      _ = (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ (j + 1) := (pow_succ _ _).symm

private lemma sum_tauDiv_prime_pow_Icc_le (j p R : ℕ) (hp : p.Prime) :
    ∑ e ∈ Finset.Icc (1 : ℕ) R, tauDiv j (p ^ e) ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ j - 1 := by
  have h_split : Finset.range (R + 1) = insert 0 (Finset.Icc (1 : ℕ) R) := by
    ext e
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc (1 : ℕ) R := by simp
  have h_le := sum_tauDiv_prime_pow_le j p R hp
  rw [h_split, Finset.sum_insert h0, pow_zero, tauDiv_one] at h_le
  linarith

private lemma factorization_le_self (n p : ℕ) : n.factorization p ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  by_cases hp : p.Prime
  · have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    have hlt : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
    have h2p : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
      Nat.pow_le_pow_left hp.two_le _
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]

private lemma sum_le_prod_of_primeFactors_subset {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) (hf_nn : ∀ n, 0 ≤ f n) (R : ℕ) :
    ∀ (S₀ : Finset ℕ), (∀ p ∈ S₀, p.Prime) →
      ∀ (A : Finset ℕ), A ⊆ Finset.Icc (1 : ℕ) R → (∀ a ∈ A, a.primeFactors ⊆ S₀) →
        ∑ a ∈ A, f a ≤ ∏ p ∈ S₀, ∑ e ∈ Finset.range (R + 1), f (p ^ e) := by
  intro S₀
  induction S₀ using Finset.induction with
  | empty =>
    intro _ A hAR hAS
    simp only [Finset.prod_empty]
    have hA1 : A ⊆ {1} := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hAR ha)).1
      have hpf : a.primeFactors = ∅ := Finset.subset_empty.mp (hAS a ha)
      rw [Finset.mem_singleton]
      by_contra hne
      have : a.minFac ∈ a.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact ⟨Nat.minFac_prime hne, Nat.minFac_dvd a, by omega⟩
      rw [hpf] at this
      exact Finset.notMem_empty _ this
    calc
      ∑ a ∈ A, f a ≤ ∑ a ∈ ({1} : Finset ℕ), f a :=
        Finset.sum_le_sum_of_subset_of_nonneg hA1 fun _ _ _ ↦ hf_nn _
      _ = 1 := by simp [hf.map_one]
  | insert p S₀ hpS ih =>
    intro hS₀ A hAR hAS
    have hp : p.Prime := hS₀ p (Finset.mem_insert_self p S₀)
    have hS₀' : ∀ q ∈ S₀, q.Prime := fun q hq ↦ hS₀ q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    let A' : Finset ℕ := A.image (fun a ↦ ordCompl[p] a)
    have hA'R : A' ⊆ Finset.Icc (1 : ℕ) R := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
      have haR := Finset.mem_Icc.mp (hAR ha)
      exact Finset.mem_Icc.mpr ⟨Nat.ordCompl_pos p (by omega), (Nat.ordCompl_le a p).trans haR.2⟩
    have hA'S : ∀ m ∈ A', m.primeFactors ⊆ S₀ := by
      intro m hm q hq
      rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
      have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp (hAR ha)).1; omega
      rw [Nat.mem_primeFactors] at hq
      have hqa : q ∈ a.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq.1, hq.2.1.trans (Nat.ordCompl_dvd a p), ha0⟩
      have hq_ins := hAS a ha hqa
      rcases Finset.mem_insert.mp hq_ins with rfl | hqS
      · exact False.elim (Nat.not_dvd_ordCompl hp ha0 hq.2.1)
      · exact hqS
    have h_sum_le : ∑ a ∈ A, f a ≤
        (∑ e ∈ Finset.range (R + 1), f (p ^ e)) * (∑ m ∈ A', f m) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      let emb : ℕ → ℕ × ℕ := fun a ↦ (a.factorization p, ordCompl[p] a)
      let g : ℕ × ℕ → ℝ := fun em ↦ f (p ^ em.1) * f em.2
      calc
        ∑ a ∈ A, f a = ∑ a ∈ A, g (emb a) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp (hAR ha)).1; omega
          conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self a p]
          exact hf.map_mul_of_coprime ((Nat.coprime_ordCompl hp ha0).pow_left _)
        _ ≤ ∑ em ∈ Finset.range (R + 1) ×ˢ A', g em :=
          sum_le_sum_of_inj_map A (Finset.range (R + 1) ×ˢ A') emb g
            (fun a ha ↦ by
              have haR := (Finset.mem_Icc.mp (hAR ha)).2
              simp only [emb, Finset.mem_product, Finset.mem_range_succ_iff]
              exact ⟨(factorization_le_self a p).trans haR, Finset.mem_image_of_mem _ ha⟩)
            (fun a₁ _ a₂ _ h12 ↦ by
              simp only [emb, Prod.mk.injEq] at h12
              calc
                a₁ = ordProj[p] a₁ * ordCompl[p] a₁ := (Nat.ordProj_mul_ordCompl_eq_self a₁ p).symm
                _ = ordProj[p] a₂ * ordCompl[p] a₂ := by rw [h12.2, h12.1]
                _ = a₂ := Nat.ordProj_mul_ordCompl_eq_self a₂ p)
            (fun _ _ ↦ mul_nonneg (hf_nn _) (hf_nn _))
    have h_nn : 0 ≤ ∑ e ∈ Finset.range (R + 1), f (p ^ e) :=
      Finset.sum_nonneg fun _ _ ↦ hf_nn _
    exact h_sum_le.trans (mul_le_mul_of_nonneg_left (ih hS₀' A' hA'R hA'S) h_nn)

private lemma sum_le_prod_of_primeFactors_eq {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) (hf_nn : ∀ n, 0 ≤ f n) (R : ℕ) :
    ∀ (S₀ : Finset ℕ), (∀ p ∈ S₀, p.Prime) →
      ∀ (B : Finset ℕ), B ⊆ Finset.Icc (1 : ℕ) R → (∀ b ∈ B, b.primeFactors = S₀) →
        ∑ b ∈ B, f b ≤ ∏ p ∈ S₀, ∑ e ∈ Finset.Icc (1 : ℕ) R, f (p ^ e) := by
  intro S₀
  induction S₀ using Finset.induction with
  | empty =>
    intro _ B hBR hBS
    simp only [Finset.prod_empty]
    refine sum_le_prod_of_primeFactors_subset hf hf_nn R ∅ (by simp) B hBR ?_ |>.trans (by simp)
    intro b hb
    rw [hBS b hb]
  | insert p S₀ hpS ih =>
    intro hS₀ B hBR hBS
    have hp : p.Prime := hS₀ p (Finset.mem_insert_self p S₀)
    have hS₀' : ∀ q ∈ S₀, q.Prime := fun q hq ↦ hS₀ q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    let B' : Finset ℕ := B.image (fun b ↦ ordCompl[p] b)
    have hB'R : B' ⊆ Finset.Icc (1 : ℕ) R := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨b, hb, rfl⟩
      have hbR := Finset.mem_Icc.mp (hBR hb)
      exact Finset.mem_Icc.mpr ⟨Nat.ordCompl_pos p (by omega), (Nat.ordCompl_le b p).trans hbR.2⟩
    have hB'S : ∀ m ∈ B', m.primeFactors = S₀ := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨b, hb, rfl⟩
      have hb0 : b ≠ 0 := by have := (Finset.mem_Icc.mp (hBR hb)).1; omega
      have hm0 : ordCompl[p] b ≠ 0 := (Nat.ordCompl_pos p hb0).ne'
      ext q
      constructor
      · intro hq
        rw [Nat.mem_primeFactors] at hq
        have hqb : q ∈ b.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq.1, hq.2.1.trans (Nat.ordCompl_dvd b p), hb0⟩
        rw [hBS b hb] at hqb
        rcases Finset.mem_insert.mp hqb with rfl | hqS
        · exact False.elim (Nat.not_dvd_ordCompl hp hb0 hq.2.1)
        · exact hqS
      · intro hqS
        have hqp : q ≠ p := fun h ↦ hpS (h ▸ hqS)
        have hq_prime : q.Prime := hS₀' q hqS
        have hqb : q ∈ b.primeFactors := by
          rw [hBS b hb]
          exact Finset.mem_insert_of_mem hqS
        have hqdvd : q ∣ b := Nat.dvd_of_mem_primeFactors hqb
        have hq_cop : q.Coprime (ordProj[p] b) :=
          (hq_prime.coprime_iff_not_dvd.mpr
            fun h ↦ hqp (((hp.dvd_iff_eq hq_prime.ne_one).mp h).symm)).pow_right _
        rw [← Nat.ordProj_mul_ordCompl_eq_self b p, mul_comm] at hqdvd
        exact Nat.mem_primeFactors.mpr ⟨hq_prime, hq_cop.dvd_of_dvd_mul_right hqdvd, hm0⟩
    have h_sum_le : ∑ b ∈ B, f b ≤
        (∑ e ∈ Finset.Icc (1 : ℕ) R, f (p ^ e)) * (∑ m ∈ B', f m) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      let emb : ℕ → ℕ × ℕ := fun b ↦ (b.factorization p, ordCompl[p] b)
      let g : ℕ × ℕ → ℝ := fun em ↦ f (p ^ em.1) * f em.2
      calc
        ∑ b ∈ B, f b = ∑ b ∈ B, g (emb b) := by
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hb0 : b ≠ 0 := by have := (Finset.mem_Icc.mp (hBR hb)).1; omega
          conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self b p]
          exact hf.map_mul_of_coprime ((Nat.coprime_ordCompl hp hb0).pow_left _)
        _ ≤ ∑ em ∈ Finset.Icc (1 : ℕ) R ×ˢ B', g em :=
          sum_le_sum_of_inj_map B (Finset.Icc (1 : ℕ) R ×ˢ B') emb g
            (fun b hb ↦ by
              have hbR := Finset.mem_Icc.mp (hBR hb)
              have hp_in : p ∈ b.primeFactors := by
                rw [hBS b hb]
                exact Finset.mem_insert_self p S₀
              have he_pos : 1 ≤ b.factorization p :=
                Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hp_in)
              simp only [emb, Finset.mem_product, Finset.mem_Icc]
              exact ⟨⟨he_pos, (factorization_le_self b p).trans hbR.2⟩, Finset.mem_image_of_mem _ hb⟩)
            (fun b₁ _ b₂ _ h12 ↦ by
              simp only [emb, Prod.mk.injEq] at h12
              calc
                b₁ = ordProj[p] b₁ * ordCompl[p] b₁ := (Nat.ordProj_mul_ordCompl_eq_self b₁ p).symm
                _ = ordProj[p] b₂ * ordCompl[p] b₂ := by rw [h12.2, h12.1]
                _ = b₂ := Nat.ordProj_mul_ordCompl_eq_self b₂ p)
            (fun _ _ ↦ mul_nonneg (hf_nn _) (hf_nn _))
    have h_nn : 0 ≤ ∑ e ∈ Finset.Icc (1 : ℕ) R, f (p ^ e) :=
      Finset.sum_nonneg fun _ _ ↦ hf_nn _
    exact h_sum_le.trans (mul_le_mul_of_nonneg_left (ih hS₀' B' hB'R hB'S) h_nn)

/-! ### Section 3: Abstract Selberg Optimal Weights Theorem on `BoundingSieve` -/

private noncomputable def selbergG (s : BoundingSieve) (R : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ R), s.selbergTerms l

private lemma one_le_selbergG (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    1 ≤ selbergG s R := by
  unfold selbergG
  have h1 : (1 : ℕ) ∈ s.prodPrimes.divisors.filter (· ≤ R) := by
    simp [s.prodPrimes_ne_zero, hR]
  calc
    (1 : ℝ) = s.selbergTerms 1 := s.selbergTerms_isMultiplicative.map_one.symm
    _ ≤ ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ R), s.selbergTerms l := by
      refine Finset.single_le_sum (fun l hl ↦ ?_) h1
      exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le

private noncomputable def selbergWeight (s : BoundingSieve) (R : ℕ) (d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    ((μ d : ℝ) / (s.nu d * selbergG s R)) *
      ∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ d ∣ l ∧ l ≤ R), s.selbergTerms l
  else 0

private lemma selbergWeight_one (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    selbergWeight s R 1 = 1 := by
  unfold selbergWeight
  rw [if_pos (one_dvd _)]
  have hG : (selbergG s R) ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_selbergG s R hR)).ne'
  have h_filt : s.prodPrimes.divisors.filter (fun l ↦ 1 ∣ l ∧ l ≤ R) =
      s.prodPrimes.divisors.filter (· ≤ R) := by
    ext l
    simp
  rw [h_filt, ArithmeticFunction.moebius_apply_one, s.nu_mult.map_one]
  change (((1 : ℤ) : ℝ) / (1 * selbergG s R)) * selbergG s R = 1
  push_cast
  field_simp

private lemma selbergWeight_zero (s : BoundingSieve) (R : ℕ) :
    selbergWeight s R 0 = 0 := by
  unfold selbergWeight
  rw [if_neg]
  simp [s.prodPrimes_ne_zero]

private lemma selbergWeight_eq_zero_of_gt (s : BoundingSieve) (R : ℕ) {d : ℕ} (hd : R < d) :
    selbergWeight s R d = 0 := by
  unfold selbergWeight
  split_ifs with hdP
  · have h_empty : s.prodPrimes.divisors.filter (fun l ↦ d ∣ l ∧ l ≤ R) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l hl ⟨hdl, hlR⟩
      have hl_pos : 0 < l := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero
        (Nat.dvd_of_mem_divisors hl))
      have : d ≤ l := Nat.le_of_dvd hl_pos hdl
      omega
    rw [h_empty, Finset.sum_empty, mul_zero]
  · rfl

private lemma abs_selbergWeight_le_one (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) (d : ℕ) :
    |selbergWeight s R d| ≤ 1 := by
  unfold selbergWeight
  split_ifs with hdP
  · have hG_pos : 0 < selbergG s R := lt_of_lt_of_le zero_lt_one (one_le_selbergG s R hR)
    have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
    have h_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
    have h_mu : |(μ d : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree h_sq
    have h_sum_nn : 0 ≤ ∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ d ∣ l ∧ l ≤ R),
        s.selbergTerms l :=
      Finset.sum_nonneg fun l hl ↦
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
    rw [abs_mul, abs_div, h_mu, abs_of_pos (mul_pos hnu_pos hG_pos), abs_of_nonneg h_sum_nn,
      one_div_mul_eq_div, div_le_one (mul_pos hnu_pos hG_pos)]
    have hd_pos : 0 < d := Nat.pos_of_ne_zero h_sq.ne_zero
    let L1 := s.prodPrimes.divisors.filter (fun l₁ ↦ l₁ ∣ d)
    let M1 := (s.prodPrimes / d).divisors.filter (fun m ↦ d * m ≤ R)
    have h_rewrite_sum : ∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ d ∣ l ∧ l ≤ R),
          s.selbergTerms l =
        s.selbergTerms d * ∑ m ∈ M1, s.selbergTerms m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun l _ ↦ l / d) ?_ ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_filter, Nat.mem_divisors] at hl
        simp only [M1, Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨Nat.div_dvd_div hl.2.1 hl.1.1, Nat.div_ne_zero_iff.mpr ⟨hd_pos.ne',
          Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hdP⟩⟩, ?_⟩
        rw [Nat.mul_div_cancel' hl.2.1]
        exact hl.2.2
      · intro l₁ hl₁ l₂ hl₂ h12
        simp only [Finset.mem_filter] at hl₁ hl₂
        calc
          l₁ = d * (l₁ / d) := (Nat.mul_div_cancel' hl₁.2.1).symm
          _ = d * (l₂ / d) := by rw [h12]
          _ = l₂ := Nat.mul_div_cancel' hl₂.2.1
      · intro m hm
        simp only [M1, Finset.mem_filter, Nat.mem_divisors] at hm
        refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hd_pos⟩
        simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, s.prodPrimes_ne_zero⟩, dvd_mul_right d m, hm.2⟩
        calc
          d * m ∣ d * (s.prodPrimes / d) := mul_dvd_mul_left d hm.1.1
          _ = s.prodPrimes := Nat.mul_div_cancel' hdP
      · intro l hl
        simp only [Finset.mem_filter, Nat.mem_divisors] at hl
        have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes hl.1.1
        have h_eq : d * (l / d) = l := Nat.mul_div_cancel' hl.2.1
        have h_cop : d.Coprime (l / d) :=
          Nat.coprime_of_squarefree_mul (h_eq.symm ▸ hl_sq)
        conv_lhs => rw [← h_eq]
        exact s.selbergTerms_isMultiplicative.map_mul_of_coprime h_cop
    suffices h_bound : (s.nu d)⁻¹ * (s.selbergTerms d * ∑ m ∈ M1, s.selbergTerms m) ≤
        selbergG s R by
      rw [h_rewrite_sum]
      have := mul_le_mul_of_nonneg_left h_bound hnu_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hnu_pos.ne', one_mul] at this
    rw [← mul_assoc, mul_comm (s.nu d)⁻¹,
      ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP, ← Finset.sum_filter]
    change (∑ l₁ ∈ L1, s.selbergTerms l₁) * (∑ m ∈ M1, s.selbergTerms m) ≤ selbergG s R
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    unfold selbergG
    have hP_eq : d * (s.prodPrimes / d) = s.prodPrimes := Nat.mul_div_cancel' hdP
    have h_cop_dP : d.Coprime (s.prodPrimes / d) :=
      Nat.coprime_of_squarefree_mul (hP_eq.symm ▸ s.prodPrimes_squarefree)
    have h_prod_eq : ∑ lm ∈ L1 ×ˢ M1, s.selbergTerms lm.1 * s.selbergTerms lm.2 =
        ∑ lm ∈ L1 ×ˢ M1, s.selbergTerms (lm.1 * lm.2) := by
      refine Finset.sum_congr rfl fun lm hlm ↦ ?_
      simp only [L1, M1, Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hlm
      have h_cop : lm.1.Coprime lm.2 :=
        (h_cop_dP.coprime_dvd_left hlm.1.2).coprime_dvd_right hlm.2.1.1
      exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime h_cop).symm
    rw [h_prod_eq]
    exact sum_le_sum_of_inj_map (L1 ×ˢ M1) (s.prodPrimes.divisors.filter (· ≤ R))
      (fun lm : ℕ × ℕ ↦ lm.1 * lm.2) s.selbergTerms
      (fun lm hlm ↦ by
        simp only [L1, M1, Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hlm
        simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, s.prodPrimes_ne_zero⟩, ?_⟩
        · calc
            lm.1 * lm.2 ∣ d * (s.prodPrimes / d) := mul_dvd_mul hlm.1.2 hlm.2.1.1
            _ = s.prodPrimes := hP_eq
        · have hle : lm.1 ≤ d := Nat.le_of_dvd hd_pos hlm.1.2
          exact (Nat.mul_le_mul_right lm.2 hle).trans hlm.2.2)
      (fun a ha b hb hab ↦ by
        simp only [L1, M1, Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at ha hb
        have h_gcd : ∀ x y : ℕ, x ∣ d → y ∣ s.prodPrimes / d → (x * y).gcd d = x := by
          intro x y hxd hyd
          rcases hxd with ⟨k', hk'⟩
          have h_cop_yd : y.Coprime k' := by
            have : d.Coprime y := h_cop_dP.coprime_dvd_right hyd
            rw [hk'] at this
            exact (Nat.coprime_mul_iff_left.mp this).2.symm
          rw [hk', Nat.gcd_mul_left, h_cop_yd.gcd_eq_one, mul_one]
        have ha1 : a.1 = b.1 := by
          calc
            a.1 = (a.1 * a.2).gcd d := (h_gcd a.1 a.2 ha.1.2 ha.2.1.1).symm
            _ = (b.1 * b.2).gcd d := by rw [hab]
            _ = b.1 := h_gcd b.1 b.2 hb.1.2 hb.2.1.1
        have ha1_pos : 0 < a.1 :=
          Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_pos.ne' ha.1.2)
        have ha2 : a.2 = b.2 := by
          rw [ha1] at hab ha1_pos
          exact Nat.eq_of_mul_eq_mul_left ha1_pos hab
        exact Prod.ext ha1 ha2)
      (fun l hl ↦
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le)
  · norm_num

private lemma mainSum_lambdaSquared_selbergWeight (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    s.mainSum (BoundingSieve.lambdaSquared (selbergWeight s R)) = (selbergG s R)⁻¹ := by
  have hG_pos : 0 < selbergG s R := lt_of_lt_of_le zero_lt_one (one_le_selbergG s R hR)
  have hG_ne : selbergG s R ≠ 0 := hG_pos.ne'
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have h_inner : ∀ l₀ ∈ s.prodPrimes.divisors,
      (∑ d ∈ s.prodPrimes.divisors, if l₀ ∣ d then s.nu d * selbergWeight s R d else 0) =
        if l₀ ≤ R then (μ l₀ : ℝ) * s.selbergTerms l₀ / selbergG s R else 0 := by
    intro l₀ hl₀
    have hl₀P : l₀ ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl₀
    have hl₀_pos : 0 < l₀ := Nat.pos_of_ne_zero
      (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hl₀P)
    have h_step1 : ∑ d ∈ s.prodPrimes.divisors,
          (if l₀ ∣ d then s.nu d * selbergWeight s R d else 0) =
        ∑ d ∈ s.prodPrimes.divisors, ∑ l ∈ s.prodPrimes.divisors,
          if l₀ ∣ d ∧ d ∣ l ∧ l ≤ R then ((μ d : ℝ) / selbergG s R) * s.selbergTerms l else 0 := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
      have hnu_ne : s.nu d ≠ 0 := s.nu_ne_zero hdP
      by_cases hl₀d : l₀ ∣ d
      · rw [if_pos hl₀d]
        unfold selbergWeight
        rw [if_pos hdP]
        have h_cancel : s.nu d * (((μ d : ℝ) / (s.nu d * selbergG s R)) *
              ∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ d ∣ l ∧ l ≤ R), s.selbergTerms l) =
            ((μ d : ℝ) / selbergG s R) *
              ∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ d ∣ l ∧ l ≤ R), s.selbergTerms l := by
          field_simp
        rw [h_cancel, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases h : d ∣ l ∧ l ≤ R <;> simp [hl₀d, h]
      · rw [if_neg hl₀d]
        symm
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [hl₀d]
    rw [h_step1, Finset.sum_comm]
    have h_step2 : ∀ l ∈ s.prodPrimes.divisors,
        (∑ d ∈ s.prodPrimes.divisors,
          if l₀ ∣ d ∧ d ∣ l ∧ l ≤ R then ((μ d : ℝ) / selbergG s R) * s.selbergTerms l else 0) =
        if l = l₀ ∧ l ≤ R then ((μ l₀ : ℝ) / selbergG s R) * s.selbergTerms l₀ else 0 := by
      intro l hl
      have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
      have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
      by_cases hcond : l₀ ∣ l ∧ l ≤ R
      · rcases hcond with ⟨hl₀l, hlR⟩
        have h_sum_mu : ∑ d ∈ s.prodPrimes.divisors,
              (if l₀ ∣ d ∧ d ∣ l ∧ l ≤ R then (μ d : ℝ) else 0) =
            if l = l₀ then (μ l₀ : ℝ) else 0 := by
          rw [← Finset.sum_filter]
          have h_bij : ∑ d ∈ s.prodPrimes.divisors.filter (fun d ↦ l₀ ∣ d ∧ d ∣ l ∧ l ≤ R),
                (μ d : ℝ) =
              (μ l₀ : ℝ) * ∑ e ∈ (l / l₀).divisors, (μ e : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun d _ ↦ d / l₀) ?_ ?_ ?_ ?_
            · intro d hd
              simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
              exact ⟨Nat.div_dvd_div hd.2.1 hd.2.2.1,
                Nat.div_ne_zero_iff.mpr ⟨hl₀_pos.ne',
                  Nat.le_of_dvd (Nat.pos_of_ne_zero hl_sq.ne_zero) hl₀l⟩⟩
            · intro d₁ hd₁ d₂ hd₂ h12
              simp only [Finset.mem_filter] at hd₁ hd₂
              calc
                d₁ = l₀ * (d₁ / l₀) := (Nat.mul_div_cancel' hd₁.2.1).symm
                _ = l₀ * (d₂ / l₀) := by rw [h12]
                _ = d₂ := Nat.mul_div_cancel' hd₂.2.1
            · intro e he
              rw [Nat.mem_divisors] at he
              refine ⟨l₀ * e, ?_, Nat.mul_div_cancel_left e hl₀_pos⟩
              have hdl : l₀ * e ∣ l := by
                calc
                  l₀ * e ∣ l₀ * (l / l₀) := mul_dvd_mul_left l₀ he.1
                  _ = l := Nat.mul_div_cancel' hl₀l
              simp only [Finset.mem_filter, Nat.mem_divisors]
              exact ⟨⟨hdl.trans hlP, s.prodPrimes_ne_zero⟩, dvd_mul_right l₀ e, hdl, hlR⟩
            · intro d hd
              simp only [Finset.mem_filter] at hd
              have hd_sq : Squarefree d := hl_sq.squarefree_of_dvd hd.2.2.1
              have h_eq : l₀ * (d / l₀) = d := Nat.mul_div_cancel' hd.2.1
              have h_cop : l₀.Coprime (d / l₀) :=
                Nat.coprime_of_squarefree_mul (h_eq.symm ▸ hd_sq)
              conv_lhs => rw [← h_eq]
              exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h_cop
          rw [h_bij]
          have h_mz : ∑ e ∈ (l / l₀).divisors, (μ e : ℝ) = if l / l₀ = 1 then 1 else 0 := by
            have h_lhs : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) (l / l₀) =
                ∑ e ∈ (l / l₀).divisors, (μ e : ℝ) := by
              rw [ArithmeticFunction.coe_mul_zeta_apply]
              rfl
            rw [← h_lhs, ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
          rw [h_mz]
          have h_eq_iff : l / l₀ = 1 ↔ l = l₀ := by
            constructor
            · intro h1
              calc
                l = l₀ * (l / l₀) := (Nat.mul_div_cancel' hl₀l).symm
                _ = l₀ := by rw [h1, mul_one]
            · rintro rfl
              exact Nat.div_self hl₀_pos
          split_ifs with h1 h2 h2
          · ring
          · exact False.elim (h2 (h_eq_iff.mp h1))
          · exact False.elim (h1 (h_eq_iff.mpr h2))
          · ring
        calc
          ∑ d ∈ s.prodPrimes.divisors,
              (if l₀ ∣ d ∧ d ∣ l ∧ l ≤ R then ((μ d : ℝ) / selbergG s R) * s.selbergTerms l else 0)
            = (∑ d ∈ s.prodPrimes.divisors, if l₀ ∣ d ∧ d ∣ l ∧ l ≤ R then (μ d : ℝ) else 0) *
                (s.selbergTerms l / selbergG s R) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              split_ifs <;> ring
          _ = (if l = l₀ then (μ l₀ : ℝ) else 0) * (s.selbergTerms l / selbergG s R) := by
              rw [h_sum_mu]
          _ = if l = l₀ ∧ l ≤ R then ((μ l₀ : ℝ) / selbergG s R) * s.selbergTerms l₀ else 0 := by
              by_cases hll : l = l₀
              · subst hll; simp [hlR]; ring
              · simp [hll]
      · have hne : ¬ (l = l₀ ∧ l ≤ R) := by
          rintro ⟨rfl, hlR⟩
          exact hcond ⟨dvd_rfl, hlR⟩
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        rw [if_neg]
        rintro ⟨hl₀d, hdl, hlR⟩
        exact hcond ⟨hl₀d.trans hdl, hlR⟩
    rw [Finset.sum_congr rfl h_step2]
    rw [Finset.sum_eq_single l₀]
    · by_cases hl₀R : l₀ ≤ R
      · simp [hl₀R]; ring
      · simp [hl₀R]
    · intro l _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot hl₀)
  calc
    ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeight s R d else 0) ^ 2
      = ∑ l ∈ s.prodPrimes.divisors,
          (if l ≤ R then s.selbergTerms l else 0) / (selbergG s R) ^ 2 := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [h_inner l hl]
        have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
        have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
        have h_mu_sq : (μ l : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hl_sq
        have h_gt_ne : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
        split_ifs with hlR
        · rw [div_pow, mul_pow, h_mu_sq, one_mul]
          field_simp
        · simp
    _ = (∑ l ∈ s.prodPrimes.divisors.filter (· ≤ R), s.selbergTerms l) / (selbergG s R) ^ 2 := by
        rw [← Finset.sum_div, Finset.sum_filter]
    _ = (selbergG s R)⁻¹ := by
        change selbergG s R / (selbergG s R) ^ 2 = (selbergG s R)⁻¹
        field_simp

private lemma errSum_lambdaSquared_selbergWeight_le (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R)
    (hrem : ∀ d : ℕ, 0 < d → |s.rem d| ≤ (d : ℝ)) :
    s.errSum (BoundingSieve.lambdaSquared (selbergWeight s R)) ≤ (R : ℝ) ^ 4 := by
  unfold BoundingSieve.errSum
  have h_lam_le : ∀ d ∈ s.prodPrimes.divisors,
      |BoundingSieve.lambdaSquared (selbergWeight s R) d| ≤
        ∑ d₁ ∈ Finset.Icc (1 : ℕ) R, ∑ d₂ ∈ Finset.Icc (1 : ℕ) R,
          if d = d₁.lcm d₂ then (1 : ℝ) else 0 := by
    intro d _hd
    unfold BoundingSieve.lambdaSquared
    let term : ℕ × ℕ → ℝ := fun x ↦
      if d = x.1.lcm x.2 then |selbergWeight s R x.1| * |selbergWeight s R x.2| else 0
    let term1 : ℕ × ℕ → ℝ := fun x ↦ if d = x.1.lcm x.2 then (1 : ℝ) else 0
    calc
      |∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
          if d = d₁.lcm d₂ then selbergWeight s R d₁ * selbergWeight s R d₂ else 0|
        ≤ ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
            |if d = d₁.lcm d₂ then selbergWeight s R d₁ * selbergWeight s R d₂ else 0| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ _ ↦ ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ d.divisors ×ˢ d.divisors, term x := by
          rw [← Finset.sum_product']
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp only [term]
          split_ifs <;> simp [abs_mul]
      _ = ∑ x ∈ (d.divisors ×ˢ d.divisors).filter
            (fun x ↦ selbergWeight s R x.1 ≠ 0 ∧ selbergWeight s R x.2 ≠ 0), term x := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
          simp only [Finset.mem_filter, hx, true_and, not_and_or, Classical.not_not] at hnot
          dsimp only [term]
          rcases hnot with h1 | h2
          · simp [h1]
          · simp [h2]
      _ ≤ ∑ x ∈ (d.divisors ×ˢ d.divisors).filter
            (fun x ↦ selbergWeight s R x.1 ≠ 0 ∧ selbergWeight s R x.2 ≠ 0), term1 x := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          dsimp only [term, term1]
          split_ifs
          · exact mul_le_one₀ (abs_selbergWeight_le_one s R hR x.1) (abs_nonneg _)
              (abs_selbergWeight_le_one s R hR x.2)
          · exact le_rfl
      _ ≤ ∑ x ∈ Finset.Icc (1 : ℕ) R ×ˢ Finset.Icc (1 : ℕ) R, term1 x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by
            dsimp only [term1]; split_ifs <;> norm_num)
          intro x hx
          simp only [Finset.mem_filter] at hx
          rcases hx with ⟨_, hw1, hw2⟩
          have hx10 : x.1 ≠ 0 := fun h0 ↦ hw1 (h0 ▸ selbergWeight_zero s R)
          have hx20 : x.2 ≠ 0 := fun h0 ↦ hw2 (h0 ▸ selbergWeight_zero s R)
          have hx1R : x.1 ≤ R := by
            by_contra hgt; exact hw1 (selbergWeight_eq_zero_of_gt s R (not_le.mp hgt))
          have hx2R : x.2 ≤ R := by
            by_contra hgt; exact hw2 (selbergWeight_eq_zero_of_gt s R (not_le.mp hgt))
          simp only [Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨Nat.pos_of_ne_zero hx10, hx1R⟩, ⟨Nat.pos_of_ne_zero hx20, hx2R⟩⟩
      _ = ∑ d₁ ∈ Finset.Icc (1 : ℕ) R, ∑ d₂ ∈ Finset.Icc (1 : ℕ) R,
            if d = d₁.lcm d₂ then (1 : ℝ) else 0 := by
          dsimp only [term1]
          rw [← Finset.sum_product']
  calc
    ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared (selbergWeight s R) d| * |s.rem d|
      ≤ ∑ d ∈ s.prodPrimes.divisors,
          (∑ d₁ ∈ Finset.Icc (1 : ℕ) R, ∑ d₂ ∈ Finset.Icc (1 : ℕ) R,
            if d = d₁.lcm d₂ then (1 : ℝ) else 0) * |s.rem d| := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        exact mul_le_mul_of_nonneg_right (h_lam_le d hd) (abs_nonneg _)
    _ = ∑ d₁ ∈ Finset.Icc (1 : ℕ) R, ∑ d₂ ∈ Finset.Icc (1 : ℕ) R,
          ∑ d ∈ s.prodPrimes.divisors, if d = d₁.lcm d₂ then |s.rem d| else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₂ _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        split_ifs <;> ring
    _ ≤ ∑ _d₁ ∈ Finset.Icc (1 : ℕ) R, ∑ _d₂ ∈ Finset.Icc (1 : ℕ) R, ((R : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ ?_
        simp only [Finset.mem_Icc] at hd₁ hd₂
        by_cases hmem : d₁.lcm d₂ ∈ s.prodPrimes.divisors
        · rw [Finset.sum_eq_single (d₁.lcm d₂)]
          · rw [if_pos rfl]
            have hlcm_pos : 0 < d₁.lcm d₂ := Nat.pos_of_ne_zero
              (Nat.lcm_ne_zero (by omega) (by omega))
            have hlcm_le : d₁.lcm d₂ ≤ R ^ 2 := by
              have hdvd : d₁.lcm d₂ ∣ d₁ * d₂ :=
                Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁)
              have hle1 : d₁.lcm d₂ ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos hd₁.1 hd₂.1) hdvd
              have hle2 : d₁ * d₂ ≤ R * R := Nat.mul_le_mul hd₁.2 hd₂.2
              simpa [sq] using hle1.trans hle2
            exact (hrem _ hlcm_pos).trans (by exact_mod_cast hlcm_le)
          · intro d _ hne; simp [hne]
          · intro hnot; exact False.elim (hnot hmem)
        · rw [Finset.sum_eq_zero]
          · positivity
          · intro d hd
            rw [if_neg]
            rintro rfl
            exact hmem hd
    _ = (R : ℝ) ^ 4 := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

private lemma siftedSum_le_selberg (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R)
    (hrem : ∀ d : ℕ, 0 < d → |s.rem d| ≤ (d : ℝ)) :
    s.siftedSum ≤ s.totalMass / selbergG s R + (R : ℝ) ^ 4 := by
  have h_ub := BoundingSieve.upperMoebius_lambdaSquared (selbergWeight s R)
    (selbergWeight_one s R hR)
  calc
    s.siftedSum ≤ s.totalMass * s.mainSum (BoundingSieve.lambdaSquared (selbergWeight s R)) +
        s.errSum (BoundingSieve.lambdaSquared (selbergWeight s R)) :=
      s.siftedSum_le_mainSum_errSum_of_upperMoebius _ h_ub
    _ = s.totalMass / selbergG s R +
        s.errSum (BoundingSieve.lambdaSquared (selbergWeight s R)) := by
      rw [mainSum_lambdaSquared_selbergWeight s R hR, div_eq_mul_inv]
    _ ≤ s.totalMass / selbergG s R + (R : ℝ) ^ 4 := by
      gcongr
      exact errSum_lambdaSquared_selbergWeight_le s R hR hrem

/-! ### Section 4: Shifted-Prime Sieve Instance & Local Density `omega` -/

private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction with
  | empty => simp
  | insert p s hpS ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    have hcop : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq ↦
        hp.coprime_iff_not_dvd.mpr fun hdvd ↦
          hpS (((hs' q hq).dvd_iff_eq hp.ne_one).mp hdvd ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs'⟩

private def shiftedProd (S : Finset ℕ) (P L n : ℕ) : ℕ :=
  ∏ a ∈ S, (n + P * 2 ^ L - 2 ^ a)

private lemma two_pow_le_mul_two_pow {P L a : ℕ} (hP : 1 ≤ P) (ha : a < L) :
    2 ^ a ≤ P * 2 ^ L := by
  calc
    2 ^ a ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (le_of_lt ha)
    _ = 1 * 2 ^ L := (one_mul _).symm
    _ ≤ P * 2 ^ L := Nat.mul_le_mul_right _ hP

private lemma natCast_zmod_mod (n d : ℕ) : ((n % d : ℕ) : ZMod d) = (n : ZMod d) := by
  conv_rhs => rw [← Nat.div_add_mod n d]
  push_cast
  have hd0 : (d : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff d d).mpr dvd_rfl
  rw [hd0, zero_mul, zero_add]

private lemma dvd_shiftedProd_mod (S : Finset ℕ) {P L : ℕ} (hP : 1 ≤ P)
    (hSL : ∀ a ∈ S, a < L) (d n : ℕ) :
    d ∣ shiftedProd S P L n ↔ d ∣ shiftedProd S P L (n % d) := by
  simp only [← ZMod.natCast_eq_zero_iff, shiftedProd]
  have h_cast : ∀ m : ℕ, ((∏ a ∈ S, (m + P * 2 ^ L - 2 ^ a) : ℕ) : ZMod d) =
      ∏ a ∈ S, ((m : ZMod d) + ((P * 2 ^ L - 2 ^ a : ℕ) : ZMod d)) := by
    intro m
    push_cast
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [Nat.add_sub_assoc (two_pow_le_mul_two_pow hP (hSL a ha))]
    push_cast
    rfl
  rw [h_cast n, h_cast (n % d), natCast_zmod_mod]

private def omegaCount (S : Finset ℕ) (P L d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun r ↦ d ∣ shiftedProd S P L r)).card

private lemma omegaCount_zero (S : Finset ℕ) (P L : ℕ) : omegaCount S P L 0 = 0 := by
  simp [omegaCount]

private lemma omegaCount_one (S : Finset ℕ) (P L : ℕ) : omegaCount S P L 1 = 1 := by
  simp [omegaCount]

private lemma omegaCount_le_self (S : Finset ℕ) (P L d : ℕ) : omegaCount S P L d ≤ d := by
  unfold omegaCount
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range d)

private lemma sub_dvd_of_mod_eq {m r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (hmod : r₁ % m = r₂ % m) :
    m ∣ (r₂ - r₁) := by
  have h1 : m * (r₁ / m) + r₁ % m = r₁ := Nat.div_add_mod r₁ m
  have h2 : m * (r₂ / m) + r₂ % m = r₂ := Nat.div_add_mod r₂ m
  refine ⟨r₂ / m - r₁ / m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have hdiv_le : m * (r₁ / m) ≤ m * (r₂ / m) := by omega
  omega

private lemma omegaCount_mul_of_coprime (S : Finset ℕ) {P L : ℕ} (hP : 1 ≤ P)
    (hSL : ∀ a ∈ S, a < L) {m n : ℕ} (hmn : m.Coprime n) :
    omegaCount S P L (m * n) = omegaCount S P L m * omegaCount S P L n := by
  by_cases hm0 : m = 0
  · subst hm0; simp [omegaCount_zero]
  by_cases hn0 : n = 0
  · subst hn0; simp [omegaCount_zero]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let φ : ℕ → ℕ × ℕ := fun r ↦ (r % m, r % n)
  have hφ_inj : Set.InjOn φ (Finset.range (m * n) : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ h12
    simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    simp only [φ, Prod.mk.injEq] at h12
    wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
    · exact (this hr₂ hr₁ ⟨h12.1.symm, h12.2.symm⟩ (le_of_not_ge hle)).symm
    have hdvd : m * n ∣ (r₂ - r₁) :=
      hmn.mul_dvd_of_dvd_of_dvd (sub_dvd_of_mod_eq hle h12.1) (sub_dvd_of_mod_eq hle h12.2)
    by_contra hne
    have hpos : 0 < r₂ - r₁ := by omega
    have : m * n ≤ r₂ - r₁ := Nat.le_of_dvd hpos hdvd
    omega
  have hφ_surj : (Finset.range (m * n)).image φ = Finset.range m ×ˢ Finset.range n := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro ab hab
      rcases Finset.mem_image.mp hab with ⟨r, _, rfl⟩
      simp only [φ, Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.mod_lt r hm_pos, Nat.mod_lt r hn_pos⟩
    · rw [Finset.card_image_of_injOn hφ_inj, Finset.card_product, Finset.card_range,
        Finset.card_range, Finset.card_range]
  unfold omegaCount
  rw [← Finset.card_product]
  have h_img_filt : ((Finset.range (m * n)).filter (fun r ↦ m * n ∣ shiftedProd S P L r)).image φ =
      ((Finset.range m).filter (fun r₁ ↦ m ∣ shiftedProd S P L r₁)) ×ˢ
        ((Finset.range n).filter (fun r₂ ↦ n ∣ shiftedProd S P L r₂)) := by
    ext ab
    constructor
    · intro hab
      rcases Finset.mem_image.mp hab with ⟨r, hr, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have hm_dvd : m ∣ shiftedProd S P L (r % m) :=
        (dvd_shiftedProd_mod S hP hSL m r).mp ((dvd_mul_right m n).trans hr.2)
      have hn_dvd : n ∣ shiftedProd S P L (r % n) :=
        (dvd_shiftedProd_mod S hP hSL n r).mp ((dvd_mul_left n m).trans hr.2)
      simp only [φ, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨Nat.mod_lt r hm_pos, hm_dvd⟩, ⟨Nat.mod_lt r hn_pos, hn_dvd⟩⟩
    · intro hab
      have hab_range : ab ∈ (Finset.range (m * n)).image φ := by
        rw [hφ_surj]
        simp only [Finset.mem_product, Finset.mem_filter] at hab ⊢
        exact ⟨hab.1.1, hab.2.1⟩
      rcases Finset.mem_image.mp hab_range with ⟨r, hr, rfl⟩
      simp only [φ, Finset.mem_product, Finset.mem_filter] at hab
      refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, ?_⟩, rfl⟩
      exact hmn.mul_dvd_of_dvd_of_dvd
        ((dvd_shiftedProd_mod S hP hSL m r).mpr hab.1.2)
        ((dvd_shiftedProd_mod S hP hSL n r).mpr hab.2.2)
  rw [← h_img_filt, Finset.card_image_of_injOn]
  exact hφ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))

private lemma filter_dvd_shiftedProd_prime_eq_image (S : Finset ℕ) {P L p : ℕ}
    (hP : 1 ≤ P) (hSL : ∀ a ∈ S, a < L) (hp : p.Prime) (hpP : p ∣ P) :
    (Finset.range p).filter (fun r ↦ p ∣ shiftedProd S P L r) =
      S.image (fun a ↦ (2 ^ a) % p) := by
  have hP0 : ((P : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff P p).mpr hpP
  have h_zmod_inj : ∀ u v : ℕ, u < p → v < p → (u : ZMod p) = (v : ZMod p) → u = v := by
    intro u v hu hv huv
    wlog hle : u ≤ v generalizing u v
    · exact (this v u hv hu huv.symm (le_of_not_ge hle)).symm
    have h_sub : ((v - u : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hle, huv, sub_self]
    have hdvd : p ∣ (v - u) := (ZMod.natCast_eq_zero_iff _ _).mp h_sub
    by_contra hne
    have : p ≤ v - u := Nat.le_of_dvd (by omega) hdvd
    omega
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  have h_dvd_iff : p ∣ shiftedProd S P L r ↔ ∃ a ∈ S, (r : ZMod p) = ((2 ^ a : ℕ) : ZMod p) := by
    rw [shiftedProd, hp.prime.dvd_finsetProd_iff]
    refine exists_congr fun a ↦ and_congr_right fun ha ↦ ?_
    rw [← ZMod.natCast_eq_zero_iff,
      Nat.add_sub_assoc (two_pow_le_mul_two_pow hP (hSL a ha)),
      Nat.cast_add, Nat.cast_sub (two_pow_le_mul_two_pow hP (hSL a ha)),
      Nat.cast_mul, hP0, zero_mul, zero_sub, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨hrp, hdvd⟩
    rcases h_dvd_iff.mp hdvd with ⟨a, haS, hrz⟩
    refine ⟨a, haS, ?_⟩
    apply h_zmod_inj _ _ (Nat.mod_lt _ hp.pos) hrp
    rw [natCast_zmod_mod, hrz]
  · rintro ⟨a, haS, rfl⟩
    refine ⟨Nat.mod_lt _ hp.pos, h_dvd_iff.mpr ⟨a, haS, ?_⟩⟩
    exact natCast_zmod_mod (2 ^ a) p

private lemma omegaCount_prime_bounds (S : Finset ℕ) {P L p : ℕ}
    (hS : S.Nonempty) (hP : 1 ≤ P) (hSL : ∀ a ∈ S, a < L) (hp : p.Prime) (hpP : p ∣ P) :
    1 ≤ omegaCount S P L p ∧ omegaCount S P L p ≤ S.card := by
  unfold omegaCount
  rw [filter_dvd_shiftedProd_prime_eq_image S hP hSL hp hpP]
  exact ⟨Finset.Nonempty.card_pos (hS.image _), Finset.card_image_le⟩

private lemma omegaCount_prime_eq_card_of_not_dvd (S : Finset ℕ) {P L p : ℕ}
    (hP : 1 ≤ P) (hSL : ∀ a ∈ S, a < L) (hp : p.Prime) (hp2 : 2 < p) (hpP : p ∣ P)
    (hD : ¬ (p ∣ ∏ ab ∈ (S ×ˢ S).filter (fun ab ↦ ab.1 < ab.2), (2 ^ (ab.2 - ab.1) - 1))) :
    omegaCount S P L p = S.card := by
  unfold omegaCount
  rw [filter_dvd_shiftedProd_prime_eq_image S hP hSL hp hpP]
  refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
  by_contra hne
  have h_lt_or : a < b ∨ b < a := lt_or_gt_of_ne hne
  have h_contra : ∀ u v : ℕ, u ∈ S → v ∈ S → u < v → (2 ^ u) % p = (2 ^ v) % p → False := by
    intro u v hu hv huv hmod
    have hle : 2 ^ u ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (le_of_lt huv)
    have hdvd_diff : p ∣ (2 ^ v - 2 ^ u) := sub_dvd_of_mod_eq hle hmod
    have h_factor : 2 ^ v - 2 ^ u = 2 ^ u * (2 ^ (v - u) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt huv)]
    rw [h_factor] at hdvd_diff
    have hp_cop2 : p.Coprime (2 ^ u) :=
      (hp.coprime_iff_not_dvd.mpr fun h ↦ by
        have := Nat.le_of_dvd (by norm_num) h; omega).pow_right u
    have hp_dvd_term : p ∣ (2 ^ (v - u) - 1) := hp_cop2.dvd_of_dvd_mul_left hdvd_diff
    have h_mem : (u, v) ∈ (S ×ˢ S).filter (fun ab ↦ ab.1 < ab.2) := by
      simp [hu, hv, huv]
    exact hD (hp_dvd_term.trans (Finset.dvd_prod_of_mem _ h_mem))
  rcases h_lt_or with hab' | hba'
  · exact False.elim (h_contra a b ha hb hab' hab)
  · exact False.elim (h_contra b a hb ha hba' hab.symm)

private lemma periodic_filter_card_rem_le (Q : ℕ → Prop) [DecidablePred Q] {d : ℕ} (hd : 0 < d)
    (hper : ∀ n : ℕ, Q n ↔ Q (n % d)) (x : ℕ) :
    |((((Finset.Icc (1 : ℕ) x).filter Q).card : ℝ) -
        ((((Finset.range d).filter Q).card : ℝ) / (d : ℝ)) * (x : ℝ))| ≤ (d : ℝ) := by
  let ω := ((Finset.range d).filter Q).card
  have hω_le : ω ≤ d := (Finset.card_filter_le _ _).trans_eq (Finset.card_range d)
  have h_block_inj : ∀ k₀ len : ℕ, len ≤ d →
      Set.InjOn (· % d) (Finset.Icc (k₀ * d + 1) (k₀ * d + len) : Set ℕ) := by
    intro k₀ len hlen n₁ hn₁ n₂ hn₂ hmod
    simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
    rcases le_total n₁ n₂ with hle | hle
    · have hdvd : d ∣ (n₂ - n₁) := sub_dvd_of_mod_eq hle hmod
      by_contra hne
      have : d ≤ n₂ - n₁ := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hdvd : d ∣ (n₁ - n₂) := sub_dvd_of_mod_eq hle hmod.symm
      by_contra hne
      have : d ≤ n₁ - n₂ := Nat.le_of_dvd (by omega) hdvd
      omega
  have h_full_block : ∀ k₀ : ℕ,
      ((Finset.Icc (k₀ * d + 1) (k₀ * d + d)).filter Q).card = ω := by
    intro k₀
    have hinj := h_block_inj k₀ d le_rfl
    have h_surj : (Finset.Icc (k₀ * d + 1) (k₀ * d + d)).image (· % d) = Finset.range d := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro r hr
        rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt n hd)
      · rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.card_Icc]
        omega
    have h_filt_eq : ((Finset.Icc (k₀ * d + 1) (k₀ * d + d)).filter Q).image (· % d) =
        (Finset.range d).filter Q := by
      ext r
      constructor
      · intro hr
        rcases Finset.mem_image.mp hr with ⟨n, hn, rfl⟩
        simp only [Finset.mem_filter] at hn ⊢
        exact ⟨Finset.mem_range.mpr (Nat.mod_lt n hd), (hper n).mp hn.2⟩
      · intro hr
        simp only [Finset.mem_filter] at hr
        have hr_in : r ∈ (Finset.Icc (k₀ * d + 1) (k₀ * d + d)).image (· % d) :=
          h_surj.symm ▸ hr.1
        rcases Finset.mem_image.mp hr_in with ⟨n, hn, rfl⟩
        exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, (hper n).mpr hr.2⟩, rfl⟩
    rw [← Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
      h_filt_eq]
  have h_mult_blocks : ∀ q₀ : ℕ, ((Finset.Icc (1 : ℕ) (q₀ * d)).filter Q).card = q₀ * ω := by
    intro q₀
    induction q₀ with
    | zero => simp
    | succ q₀ ih =>
      have h_u : Finset.Icc (1 : ℕ) ((q₀ + 1) * d) =
          Finset.Icc (1 : ℕ) (q₀ * d) ∪ Finset.Icc (q₀ * d + 1) (q₀ * d + d) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union]
        have : (q₀ + 1) * d = q₀ * d + d := by ring
        omega
      have h_d : Disjoint (Finset.Icc (1 : ℕ) (q₀ * d)) (Finset.Icc (q₀ * d + 1) (q₀ * d + d)) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        simp only [Finset.mem_Icc] at hn1 hn2
        omega
      rw [h_u, Finset.filter_union, Finset.card_union_of_disjoint (h_d.mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih, h_full_block q₀, add_mul,
        one_mul]
  let q_x := x / d
  let r_x := x % d
  have hx_eq : q_x * d + r_x = x := by
    dsimp only [q_x, r_x]
    rw [mul_comm]
    exact Nat.div_add_mod x d
  have hrx_lt : r_x < d := Nat.mod_lt x hd
  have h_u_x : Finset.Icc (1 : ℕ) x =
      Finset.Icc (1 : ℕ) (q_x * d) ∪ Finset.Icc (q_x * d + 1) (q_x * d + r_x) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have h_d_x : Disjoint (Finset.Icc (1 : ℕ) (q_x * d))
      (Finset.Icc (q_x * d + 1) (q_x * d + r_x)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Icc] at hn1 hn2
    omega
  let c := ((Finset.Icc (q_x * d + 1) (q_x * d + r_x)).filter Q).card
  have hc_le : c ≤ d := by
    calc
      c ≤ (Finset.Icc (q_x * d + 1) (q_x * d + r_x)).card := Finset.card_filter_le _ _
      _ = r_x := by rw [Nat.card_Icc]; omega
      _ ≤ d := le_of_lt hrx_lt
  have h_total : ((Finset.Icc (1 : ℕ) x).filter Q).card = q_x * ω + c := by
    rw [h_u_x, Finset.filter_union, Finset.card_union_of_disjoint (h_d_x.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)), h_mult_blocks q_x]
  rw [h_total, ← hx_eq]
  push_cast
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have h_diff : ((q_x : ℝ) * (ω : ℝ) + (c : ℝ)) -
      ((ω : ℝ) / (d : ℝ)) * ((q_x : ℝ) * (d : ℝ) + (r_x : ℝ)) =
      (c : ℝ) - ((ω : ℝ) * (r_x : ℝ)) / (d : ℝ) := by
    field_simp
    ring
  rw [h_diff, abs_le]
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hc_d : (c : ℝ) ≤ (d : ℝ) := by exact_mod_cast hc_le
  have h_frac_nn : (0 : ℝ) ≤ ((ω : ℝ) * (r_x : ℝ)) / (d : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h_frac_d : ((ω : ℝ) * (r_x : ℝ)) / (d : ℝ) ≤ (d : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    have h1 : (ω : ℝ) ≤ (d : ℝ) := by exact_mod_cast hω_le
    have h2 : (r_x : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_of_lt hrx_lt)
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  constructor <;> linarith

private lemma pushforward_sum_ite (x : ℕ) (F : ℕ → ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    (∑ m ∈ (Finset.Icc (1 : ℕ) x).image F,
      if Q m then (((Finset.Icc (1 : ℕ) x).filter (fun n ↦ F n = m)).card : ℝ) else 0) =
      (((Finset.Icc (1 : ℕ) x).filter (fun n ↦ Q (F n))).card : ℝ) := by
  have h_maps : ∀ n ∈ Finset.Icc (1 : ℕ) x, F n ∈ (Finset.Icc (1 : ℕ) x).image F :=
    fun n hn ↦ Finset.mem_image_of_mem F hn
  calc
    (∑ m ∈ (Finset.Icc (1 : ℕ) x).image F,
        if Q m then (((Finset.Icc (1 : ℕ) x).filter (fun n ↦ F n = m)).card : ℝ) else 0)
      = ∑ m ∈ (Finset.Icc (1 : ℕ) x).image F,
          ∑ n ∈ (Finset.Icc (1 : ℕ) x).filter (fun n ↦ F n = m),
            (if Q (F n) then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hQm : Q m
        · rw [if_pos hQm]
          have : ∑ n ∈ (Finset.Icc (1 : ℕ) x).filter (fun n ↦ F n = m),
              (if Q (F n) then (1 : ℝ) else 0) =
            ∑ _n ∈ (Finset.Icc (1 : ℕ) x).filter (fun n ↦ F n = m), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [(Finset.mem_filter.mp hn).2, if_pos hQm]
          rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
        · rw [if_neg hQm]
          symm
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          rw [(Finset.mem_filter.mp hn).2, if_neg hQm]
    _ = ∑ n ∈ Finset.Icc (1 : ℕ) x, (if Q (F n) then (1 : ℝ) else 0) :=
        Finset.sum_fiberwise_of_maps_to h_maps _
    _ = (((Finset.Icc (1 : ℕ) x).filter (fun n ↦ Q (F n))).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ### Section 5: Bad/Good Factorization, Lower Bound on `selbergG`, and Final Proof -/

private lemma one_le_prod_real {α : Type*} (s : Finset α) (h : α → ℝ)
    (h1 : ∀ x ∈ s, 1 ≤ h x) :
    (1 : ℝ) ≤ ∏ x ∈ s, h x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ h a := h1 a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ x ∈ s, h x := ih fun x hx ↦ h1 x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma prod_union_le_mul_of_one_le {α : Type*} [DecidableEq α]
    (A B : Finset α) (h : α → ℝ) (h1 : ∀ x ∈ A ∪ B, 1 ≤ h x) :
    ∏ x ∈ A ∪ B, h x ≤ (∏ x ∈ A, h x) * (∏ x ∈ B, h x) := by
  have h_u : A ∪ B = A ∪ (B \ A) := Finset.union_sdiff_self_eq_union.symm
  have h_d : Disjoint A (B \ A) := Finset.disjoint_sdiff
  rw [h_u, Finset.prod_union h_d]
  have hA_nn : 0 ≤ ∏ x ∈ A, h x :=
    le_trans zero_le_one (one_le_prod_real A h fun x hx ↦ h1 x (Finset.mem_union_left B hx))
  refine mul_le_mul_of_nonneg_left ?_ hA_nn
  have hB_split : B = (B \ A) ∪ (B ∩ A) := (Finset.sdiff_union_inter B A).symm
  have hB_disj : Disjoint (B \ A) (B ∩ A) := Finset.disjoint_sdiff_inter B A
  conv_rhs => rw [hB_split, Finset.prod_union hB_disj]
  have hBA_nn : 0 ≤ ∏ x ∈ B \ A, h x :=
    le_trans zero_le_one (one_le_prod_real (B \ A) h fun x hx ↦
      h1 x (Finset.mem_union_right A (Finset.sdiff_subset hx)))
  have h_inter_ge : 1 ≤ ∏ x ∈ B ∩ A, h x :=
    one_le_prod_real (B ∩ A) h fun x hx ↦
      h1 x (Finset.mem_union_right A (Finset.inter_subset_left hx))
  calc
    ∏ x ∈ B \ A, h x = (∏ x ∈ B \ A, h x) * 1 := (mul_one _).symm
    _ ≤ (∏ x ∈ B \ A, h x) * (∏ x ∈ B ∩ A, h x) :=
      mul_le_mul_of_nonneg_left h_inter_ge hBA_nn

end Erdos1950Proof

theorem solution(k : ℕ) (hk : 2 ≤ k) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (x : ℕ)
        (t : Fin k ↪ ↥(Finset.range (Nat.log 2 x + 1))),
      let N := ((Finset.Icc 1 x).filter (fun n => n % 2 ≠ 0)).filter (fun n ↦
        (∀ i, (t i).val ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun j ↦
          2^j ≤ n ∧ Nat.Prime (n-2^j))) ∧
        ∀ i, x.sqrt < n-2^((t i).val))
      let S : Finset ℕ := Finset.univ.image (fun i ↦ (t i).val)
      let D : ℕ := ∏ ab ∈ (S ×ˢ S).filter (fun ab ↦ ab.1 < ab.2), (2^(ab.2-ab.1)-1)
      (N.card : ℝ) ≤
        (A*x / (((Nat.log 2 x + 1 : ℕ) : ℝ)^k)) *
          ∏ p ∈ D.primeFactors, (1+B/(p : ℝ)) := by
  open Erdos1950Proof in
  let A_small : ℝ := ((5 * k * (k + 1) : ℕ) : ℝ) ^ k
  let A_sieve : ℝ := ((20 * k : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 1)) + ((10 * k : ℕ) : ℝ) ^ k
  let A : ℝ := max A_small A_sieve
  let B : ℝ := (2 : ℝ) ^ (k + 1)
  have hA_nn : 0 ≤ A := le_trans (by positivity) (le_max_left A_small A_sieve)
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨A, B, hA_nn, hB_nn, fun x t ↦ ?_⟩
  intro N S D
  let L : ℕ := Nat.log 2 x + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) ^ k := by
    have : 0 < L := Nat.succ_pos _
    positivity
  have h_prodD_ge_one : (1 : ℝ) ≤ ∏ p ∈ D.primeFactors, (1 + B / (p : ℝ)) := by
    refine one_le_prod_real D.primeFactors _ fun p _ ↦ ?_
    have : 0 ≤ B / (p : ℝ) := by positivity
    linarith
  have hN_le_x : N.card ≤ x := by
    calc
      N.card ≤ (Finset.Icc 1 x).card :=
        (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
      _ = x := by rw [Nat.card_Icc]; omega
  let q : ℕ := (L - 1) / (5 * k)
  by_cases hq : q < k + 1
  · -- Small-x regime: trivial bound `N.card ≤ x` suffices!
    have hL_le : L ≤ 5 * k * (k + 1) := by
      have hk5_pos : 0 < 5 * k := by omega
      have hdiv : L - 1 < (k + 1) * (5 * k) := (Nat.div_lt_iff_lt_mul hk5_pos).mp hq
      have hcomm : (k + 1) * (5 * k) = 5 * k * (k + 1) := by ring
      have hL1 : 1 ≤ L := Nat.succ_pos _
      omega
    have hLk_le : (L : ℝ) ^ k ≤ A_small := by
      dsimp only [A_small]
      exact pow_le_pow_left₀ (Nat.cast_nonneg L) (by exact_mod_cast hL_le) k
    have hLk_le_A : (L : ℝ) ^ k ≤ A := hLk_le.trans (le_max_left _ _)
    calc
      (N.card : ℝ) ≤ (x : ℝ) := by exact_mod_cast hN_le_x
      _ = (((L : ℝ) ^ k) * (x : ℝ) / ((L : ℝ) ^ k)) * 1 := by
        field_simp
      _ ≤ (A * (x : ℝ) / ((L : ℝ) ^ k)) * ∏ p ∈ D.primeFactors, (1 + B / (p : ℝ)) := by
        have h1 : ((L : ℝ) ^ k) * (x : ℝ) / ((L : ℝ) ^ k) ≤ A * (x : ℝ) / ((L : ℝ) ^ k) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hLk_le_A (Nat.cast_nonneg x)) hL_pos.le
        have h_nn : 0 ≤ ((L : ℝ) ^ k) * (x : ℝ) / ((L : ℝ) ^ k) := by positivity
        exact mul_le_mul h1 h_prodD_ge_one zero_le_one (h_nn.trans h1)
  · -- Sieve regime: `k + 1 ≤ q`
    replace hq : k + 1 ≤ q := not_lt.mp hq
    have hq_pos : 1 ≤ q := by omega
    have hk_pos : 1 ≤ k := by omega
    have hx_ne : x ≠ 0 := by
      intro hx0
      subst hx0
      have : L = 1 := by simp [L]
      have : q = 0 := by simp [q, this]
      omega
    let M : ℕ := 2 ^ q
    let R : ℕ := M ^ k
    have hM_pos : 1 ≤ M := Nat.one_le_two_pow
    have hR_eq : R = 2 ^ (q * k) := (pow_mul 2 q k).symm
    have hR_pos : 1 ≤ R := by rw [hR_eq]; exact Nat.one_le_two_pow
    have hk_lt_R : k < R := by
      have h1 : k < q := by omega
      have h2 : q < 2 ^ q := Nat.lt_two_pow_self
      have h3 : 2 ^ q ≤ (2 ^ q) ^ k := Nat.le_self_pow (by omega) _
      exact lt_of_lt_of_le (lt_trans h1 h2) h3
    have hR5_le_x : R ^ 5 ≤ x := by
      have h5qk : 5 * (q * k) ≤ L - 1 := by
        have hdiv : (5 * k) * q ≤ L - 1 := Nat.mul_div_le (L - 1) (5 * k)
        linarith
      calc
        R ^ 5 = (2 ^ (q * k)) ^ 5 := by rw [hR_eq]
        _ = 2 ^ (5 * (q * k)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) h5qk
        _ ≤ x := by
          have hL1 : L - 1 = Nat.log 2 x := rfl
          rw [hL1]
          exact Nat.pow_log_le_self 2 hx_ne
    have hR_le_sqrt : R ≤ x.sqrt := by
      rw [Nat.le_sqrt]
      have h25 : R * R ≤ R ^ 5 := by
        have : R * R = R ^ 2 := (sq R).symm
        rw [this]
        exact Nat.pow_le_pow_right hR_pos (by norm_num)
      exact h25.trans hR5_le_x
    have hL_le_10kq : L ≤ 10 * k * q := by
      have hk5_pos : 0 < 5 * k := by omega
      have hmod : (L - 1) % (5 * k) < 5 * k := Nat.mod_lt _ hk5_pos
      have h_eq : (5 * k) * q + (L - 1) % (5 * k) = L - 1 := Nat.div_add_mod (L - 1) (5 * k)
      have h5kq : 5 * k ≤ (5 * k) * q := Nat.le_mul_of_pos_right _ hq_pos
      have h10 : 10 * k * q = (5 * k) * q + (5 * k) * q := by ring
      have hL1 : 1 ≤ L := Nat.succ_pos _
      omega
    -- Properties of `S` and `D`
    have hS_card : S.card = k := by
      have hinj : Function.Injective (fun i : Fin k ↦ (t i).val) :=
        fun i j hij ↦ t.injective (Subtype.ext hij)
      dsimp only [S]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hS_nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSL : ∀ a ∈ S, a < L := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact Finset.mem_range.mp (t i).2
    have hD_pos : 0 < D := by
      refine Finset.prod_pos fun ab hab ↦ ?_
      have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
      have hpow : 2 ≤ 2 ^ (ab.2 - ab.1) := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (ab.2 - ab.1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    -- Define `primesP`, `P`, `F`, `nu`, and `s : BoundingSieve`
    let primesP : Finset ℕ := (Finset.Ioc k R).filter Nat.Prime
    have h_primesP : ∀ p ∈ primesP, p.Prime := fun _ hp ↦ (Finset.mem_filter.mp hp).2
    let P : ℕ := ∏ p ∈ primesP, p
    have hP_sq : Squarefree P := squarefree_prod_primes primesP h_primesP
    have hP_pos : 1 ≤ P := Nat.pos_of_ne_zero hP_sq.ne_zero
    have hP_pf : P.primeFactors = primesP := Nat.primeFactors_prod h_primesP
    let F : ℕ → ℕ := shiftedProd S P L
    let nu : ArithmeticFunction ℝ :=
      ⟨fun d ↦ (omegaCount S P L d : ℝ) / (d : ℝ), by simp [omegaCount_zero]⟩
    have hnu_mult : nu.IsMultiplicative := by
      rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
      refine ⟨by simp [nu, omegaCount_one], fun {m n} _ _ hmn ↦ ?_⟩
      dsimp only [nu, ArithmeticFunction.coe_mk]
      rw [omegaCount_mul_of_coprime S hP_pos hSL hmn]
      push_cast
      exact (div_mul_div_comm _ _ _ _).symm
    let s : BoundingSieve := {
      support := (Finset.Icc (1 : ℕ) x).image F
      prodPrimes := P
      prodPrimes_squarefree := hP_sq
      weights := fun m ↦ (((Finset.Icc (1 : ℕ) x).filter (fun n ↦ F n = m)).card : ℝ)
      weights_nonneg := fun _ ↦ Nat.cast_nonneg _
      totalMass := (x : ℝ)
      nu := nu
      nu_mult := hnu_mult
      nu_pos_of_prime := fun p hp hpP ↦ by
        have hbounds := omegaCount_prime_bounds S hS_nonempty hP_pos hSL hp hpP
        dsimp only [nu, ArithmeticFunction.coe_mk]
        have : (0 : ℝ) < (omegaCount S P L p : ℝ) := by
          have : 0 < omegaCount S P L p := hbounds.1
          positivity
        have : (0 : ℝ) < (p : ℝ) := by have := hp.pos; positivity
        positivity
      nu_lt_one_of_prime := fun p hp hpP ↦ by
        have hp_in : p ∈ primesP := by
          rw [← hP_pf]
          exact Nat.mem_primeFactors.mpr ⟨hp, hpP, hP_sq.ne_zero⟩
        have hkp : k < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_in).1).1
        have hbounds := omegaCount_prime_bounds S hS_nonempty hP_pos hSL hp hpP
        dsimp only [nu, ArithmeticFunction.coe_mk]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by have := hp.pos; positivity
        rw [div_lt_one hp_pos]
        have hle : omegaCount S P L p ≤ k := hS_card ▸ hbounds.2
        exact_mod_cast lt_of_le_of_lt hle hkp
    }
    -- 1. Show `(N.card : ℝ) ≤ s.siftedSum`
    have h_sifted_eq : s.siftedSum =
        (((Finset.Icc (1 : ℕ) x).filter (fun n ↦ P.Coprime (F n))).card : ℝ) :=
      pushforward_sum_ite x F (fun m ↦ P.Coprime m)
    have hN_sub : N ⊆ (Finset.Icc (1 : ℕ) x).filter (fun n ↦ P.Coprime (F n)) := by
      intro n hn
      have hn_mem := Finset.mem_filter.mp hn
      have hn_Icc : n ∈ Finset.Icc (1 : ℕ) x := (Finset.mem_filter.mp hn_mem.1).1
      refine Finset.mem_filter.mpr ⟨hn_Icc, ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hgcd
      have hp : (P.gcd (F n)).minFac.Prime := Nat.minFac_prime hgcd
      let p := (P.gcd (F n)).minFac
      have hpP : p ∣ P := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left P (F n))
      have hpF : p ∣ F n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right P (F n))
      have hp_in : p ∈ primesP := by
        rw [← hP_pf]
        exact Nat.mem_primeFactors.mpr ⟨hp, hpP, hP_sq.ne_zero⟩
      have hpR : p ≤ R := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_in).1).2
      have hp_sqrt : p ≤ x.sqrt := hpR.trans hR_le_sqrt
      rcases (hp.prime.dvd_finsetProd_iff _).mp hpF with ⟨a, haS, hpa⟩
      rcases Finset.mem_image.mp haS with ⟨i, _, rfl⟩
      have hi1 := Finset.mem_filter.mp (hn_mem.2.1 i)
      have h2a_le : 2 ^ (t i).val ≤ n := hi1.2.1
      have h_prime_diff : (n - 2 ^ (t i).val).Prime := hi1.2.2
      have h_gt_sqrt : x.sqrt < n - 2 ^ (t i).val := hn_mem.2.2 i
      have h_split : n + P * 2 ^ L - 2 ^ (t i).val = (n - 2 ^ (t i).val) + P * 2 ^ L := by omega
      rw [h_split] at hpa
      have hp_dvd_diff : p ∣ (n - 2 ^ (t i).val) :=
        (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpP _)).mpr hpa
      have hp_eq : p = n - 2 ^ (t i).val :=
        (h_prime_diff.dvd_iff_eq hp.ne_one).mp hp_dvd_diff |>.symm
      omega
    have hN_le_sifted : (N.card : ℝ) ≤ s.siftedSum := by
      rw [h_sifted_eq]
      exact_mod_cast Finset.card_le_card hN_sub
    -- 2. Show `∀ d > 0, |s.rem d| ≤ d`
    have h_rem : ∀ d : ℕ, 0 < d → |s.rem d| ≤ (d : ℝ) := by
      intro d hd
      have h_mult_eq : s.multSum d =
          (((Finset.Icc (1 : ℕ) x).filter (fun n ↦ d ∣ F n)).card : ℝ) :=
        pushforward_sum_ite x F (fun m ↦ d ∣ m)
      dsimp only [BoundingSieve.rem]
      rw [h_mult_eq]
      exact periodic_filter_card_rem_le (fun n ↦ d ∣ F n) hd
        (fun n ↦ dvd_shiftedProd_mod S hP_pos hSL d n) x
    -- Apply Selberg sieve bound
    have h_selberg : (N.card : ℝ) ≤ (x : ℝ) / selbergG s R + (R : ℝ) ^ 4 :=
      hN_le_sifted.trans (siftedSum_le_selberg s R hR_pos h_rem)
    -- 3. Lower-bound `selbergG s R` via `tauDiv k`
    let s_small : Finset ℕ := (Finset.range (k + 1)).filter Nat.Prime
    let s_bad : Finset ℕ := s_small ∪ D.primeFactors
    have hs_bad_prime : ∀ p ∈ s_bad, p.Prime := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact (Finset.mem_filter.mp hp1).2
      · exact Nat.prime_of_mem_primeFactors hp2
    let primesGood : Finset ℕ := primesP.filter (fun p ↦ p ∉ D.primeFactors)
    let badPart : ℕ → ℕ := fun n ↦
      ∏ p ∈ n.primeFactors.filter (· ∈ s_bad), p ^ n.factorization p
    let goodPart : ℕ → ℕ := fun n ↦
      ∏ p ∈ n.primeFactors.filter (· ∉ s_bad), p ^ n.factorization p
    have h_bg_mul : ∀ n : ℕ, n ≠ 0 → badPart n * goodPart n = n := by
      intro n hn0
      dsimp only [badPart, goodPart]
      rw [Finset.prod_filter_mul_prod_filter_not]
      exact (Nat.prod_primeFactors_pow_factorization hn0).symm
    have h_bad_pos : ∀ n : ℕ, 0 < badPart n := fun n ↦
      Finset.prod_pos fun p hp ↦
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    have h_good_pos : ∀ n : ℕ, 0 < goodPart n := fun n ↦
      Finset.prod_pos fun p hp ↦
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    have h_bg_cop : ∀ n : ℕ, (badPart n).Coprime (goodPart n) := by
      intro n
      refine Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦ ?_
      simp only [Finset.mem_filter] at hp hq
      have hp_pr := Nat.prime_of_mem_primeFactors hp.1
      have hq_pr := Nat.prime_of_mem_primeFactors hq.1
      have hpq : p ≠ q := fun h ↦ hq.2 (h ▸ hp.2)
      exact (hp_pr.coprime_iff_not_dvd.mpr fun hdvd ↦
        hpq ((hq_pr.dvd_iff_eq hp_pr.ne_one).mp hdvd).symm).pow _ _
    have h_bad_pf : ∀ n : ℕ, (badPart n).primeFactors ⊆ s_bad := by
      intro n r hr
      have hr_pr := Nat.prime_of_mem_primeFactors hr
      have hrdvd := Nat.dvd_of_mem_primeFactors hr
      rcases (hr_pr.prime.dvd_finsetProd_iff _).mp hrdvd with ⟨p, hp, hrp⟩
      simp only [Finset.mem_filter] at hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp.1
      have hr_dvd_p : r ∣ p := hr_pr.prime.dvd_of_dvd_pow hrp
      have h_eq : r = p := (hp_pr.dvd_iff_eq hr_pr.ne_one).mp hr_dvd_p |>.symm
      exact h_eq ▸ hp.2
    have h_good_pf : ∀ n : ℕ, (goodPart n).primeFactors = n.primeFactors.filter (· ∉ s_bad) := by
      intro n
      ext r
      constructor
      · intro hr
        have hr_pr := Nat.prime_of_mem_primeFactors hr
        have hrdvd := Nat.dvd_of_mem_primeFactors hr
        rcases (hr_pr.prime.dvd_finsetProd_iff _).mp hrdvd with ⟨p, hp, hrp⟩
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hr_dvd_p : r ∣ p := hr_pr.prime.dvd_of_dvd_pow hrp
        have h_eq : r = p := (hp_pr.dvd_iff_eq hr_pr.ne_one).mp hr_dvd_p |>.symm
        exact h_eq ▸ hp
      · intro hr
        have hr1 := (Finset.mem_filter.mp hr).1
        have hr_pr := Nat.prime_of_mem_primeFactors hr1
        have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hr1).2.2
        have he_pos : 1 ≤ n.factorization r :=
          Nat.Prime.factorization_pos_of_dvd hr_pr hn0 (Nat.dvd_of_mem_primeFactors hr1)
        have hdvd_pow : r ∣ r ^ n.factorization r := dvd_pow_self r (by omega)
        have hdvd_prod : r ^ n.factorization r ∣ goodPart n := Finset.dvd_prod_of_mem _ hr
        exact Nat.mem_primeFactors.mpr ⟨hr_pr, hdvd_pow.trans hdvd_prod, (h_good_pos n).ne'⟩
    let L_good : Finset ℕ :=
      (P.divisors.filter (· ≤ R)).filter (fun l ↦ l.primeFactors ⊆ primesGood)
    let A_R : Finset ℕ := (Finset.Icc (1 : ℕ) R).filter (fun a ↦ a.primeFactors ⊆ s_bad)
    let B_R : ℕ → Finset ℕ := fun l ↦
      (Finset.Icc (1 : ℕ) R).filter (fun b ↦ b.primeFactors = l.primeFactors)
    let radGood : ℕ → ℕ := fun n ↦ ∏ p ∈ (goodPart n).primeFactors, p
    have h_radGood_mem : ∀ n ∈ Finset.Icc (1 : ℕ) R, radGood n ∈ L_good := by
      intro n hn
      have hnR := Finset.mem_Icc.mp hn
      have hn0 : n ≠ 0 := by omega
      have h_gp_le : goodPart n ≤ R := by
        have : goodPart n ≤ badPart n * goodPart n :=
          Nat.le_mul_of_pos_left _ (h_bad_pos n)
        rw [h_bg_mul n hn0] at this
        exact this.trans hnR.2
      have h_rad_le : radGood n ≤ R :=
        (Nat.le_of_dvd (h_good_pos n) (Nat.prod_primeFactors_dvd (goodPart n))).trans h_gp_le
      have h_pf_sub : (goodPart n).primeFactors ⊆ primesGood := by
        rw [h_good_pf n]
        intro p hp
        simp only [Finset.mem_filter] at hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp.1
        have hp_le : p ≤ R :=
          (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp.1)).trans hnR.2
        have hp_gt_k : k < p := by
          by_contra hle
          have : p ∈ s_small :=
            Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr (not_lt.mp hle), hp_pr⟩
          exact hp.2 (Finset.mem_union_left _ this)
        have hp_not_D : p ∉ D.primeFactors := fun hD ↦ hp.2 (Finset.mem_union_right _ hD)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt_k, hp_le⟩, hp_pr⟩, hp_not_D⟩
      have h_rad_dvd_P : radGood n ∣ P :=
        Finset.prod_dvd_prod_of_subset _ _ _ (h_pf_sub.trans (Finset.filter_subset _ _))
      have h_rad_pf : (radGood n).primeFactors = (goodPart n).primeFactors :=
        Nat.primeFactors_prod_primeFactors (goodPart n)
      simp only [L_good, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨⟨h_rad_dvd_P, hP_sq.ne_zero⟩, h_rad_le⟩, h_rad_pf.symm ▸ h_pf_sub⟩
    -- Factor `∑ n ∈ Icc 1 R, tauDiv k n`
    have h_factor_sum : ∑ n ∈ Finset.Icc (1 : ℕ) R, tauDiv k n ≤
        (∑ a ∈ A_R, tauDiv k a) * (∑ l ∈ L_good, ∑ b ∈ B_R l, tauDiv k b) := by
      rw [← Finset.sum_fiberwise_of_maps_to h_radGood_mem, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _hl ↦ ?_
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      let emb : ℕ → ℕ × ℕ := fun n ↦ (badPart n, goodPart n)
      let g : ℕ × ℕ → ℝ := fun ab ↦ tauDiv k ab.1 * tauDiv k ab.2
      calc
        ∑ n ∈ (Finset.Icc (1 : ℕ) R).filter (fun n ↦ radGood n = l), tauDiv k n
          = ∑ n ∈ (Finset.Icc (1 : ℕ) R).filter (fun n ↦ radGood n = l), g (emb n) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hn0 : n ≠ 0 := by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
            conv_lhs => rw [← h_bg_mul n hn0]
            exact (tauDiv_isMultiplicative k).map_mul_of_coprime (h_bg_cop n)
        _ ≤ ∑ ab ∈ A_R ×ˢ B_R l, g ab :=
          sum_le_sum_of_inj_map _ _ emb g
            (fun n hn ↦ by
              rcases Finset.mem_filter.mp hn with ⟨hnI, hrad⟩
              have hnR := Finset.mem_Icc.mp hnI
              have hn0 : n ≠ 0 := by omega
              have hb_le : badPart n ≤ R := by
                have : badPart n ≤ badPart n * goodPart n :=
                  Nat.le_mul_of_pos_right _ (h_good_pos n)
                rw [h_bg_mul n hn0] at this
                exact this.trans hnR.2
              have hg_le : goodPart n ≤ R := by
                have : goodPart n ≤ badPart n * goodPart n :=
                  Nat.le_mul_of_pos_left _ (h_bad_pos n)
                rw [h_bg_mul n hn0] at this
                exact this.trans hnR.2
              have hl_pf : l.primeFactors = (goodPart n).primeFactors := by
                rw [← hrad]
                exact Nat.primeFactors_prod_primeFactors (goodPart n)
              simp only [emb, A_R, B_R, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨⟨h_bad_pos n, hb_le⟩, h_bad_pf n⟩,
                ⟨⟨h_good_pos n, hg_le⟩, hl_pf.symm⟩⟩)
            (fun n₁ hn₁ n₂ hn₂ h12 ↦ by
              have hn₁0 : n₁ ≠ 0 := by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1; omega
              have hn₂0 : n₂ ≠ 0 := by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1; omega
              simp only [emb, Prod.mk.injEq] at h12
              calc
                n₁ = badPart n₁ * goodPart n₁ := (h_bg_mul n₁ hn₁0).symm
                _ = badPart n₂ * goodPart n₂ := by rw [h12.1, h12.2]
                _ = n₂ := h_bg_mul n₂ hn₂0)
            (fun _ _ ↦ mul_nonneg (tauDiv_nonneg _ _) (tauDiv_nonneg _ _))
    -- Bound `∑ a ∈ A_R, tauDiv k a`
    have h_bad_bound : ∑ a ∈ A_R, tauDiv k a ≤
        (2 : ℝ) ^ (k * (k + 1)) * ∏ p ∈ D.primeFactors, (1 + B / (p : ℝ)) := by
      have h1 := sum_le_prod_of_primeFactors_subset (tauDiv_isMultiplicative k)
        (tauDiv_nonneg k) R s_bad hs_bad_prime A_R (Finset.filter_subset _ _)
        (fun _ ha ↦ (Finset.mem_filter.mp ha).2)
      have h2 : ∏ p ∈ s_bad, ∑ e ∈ Finset.range (R + 1), tauDiv k (p ^ e) ≤
          ∏ p ∈ s_bad, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ k := by
        refine Finset.prod_le_prod (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ tauDiv_nonneg _ _)
          fun p hp ↦ sum_tauDiv_prime_pow_le k p R (hs_bad_prime p hp)
      have h3 : ∏ p ∈ s_bad, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ k ≤
          (∏ p ∈ s_small, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ k) *
            (∏ p ∈ D.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ k) :=
        prod_union_le_mul_of_one_le s_small D.primeFactors _ fun p hp ↦
          one_le_inv_one_sub_inv_pow k p (hs_bad_prime p hp).two_le
      have h_small_le : ∏ p ∈ s_small, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ k ≤
          (2 : ℝ) ^ (k * (k + 1)) := by
        calc
          ∏ p ∈ s_small, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ k
            ≤ ∏ _p ∈ s_small, ((2 : ℝ) ^ k) := by
              refine Finset.prod_le_prod (fun p hp ↦ le_trans zero_le_one
                (one_le_inv_one_sub_inv_pow k p (Finset.mem_filter.mp hp).2.two_le)) fun p hp ↦ ?_
              exact inv_one_sub_inv_pow_le_two_pow k p (Finset.mem_filter.mp hp).2.two_le
          _ = ((2 : ℝ) ^ k) ^ s_small.card := Finset.prod_const _
          _ ≤ ((2 : ℝ) ^ k) ^ (k + 1) := by
              refine pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) ?_
              exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range (k + 1))
          _ = (2 : ℝ) ^ (k * (k + 1)) := (pow_mul _ _ _).symm
      have h_D_le : ∏ p ∈ D.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ k ≤
          ∏ p ∈ D.primeFactors, (1 + B / (p : ℝ)) := by
        refine Finset.prod_le_prod (fun p hp ↦ le_trans zero_le_one
          (one_le_inv_one_sub_inv_pow k p (Nat.prime_of_mem_primeFactors hp).two_le)) fun p hp ↦ ?_
        exact inv_one_sub_inv_pow_le k p (Nat.prime_of_mem_primeFactors hp).two_le
      have h_nn1 : 0 ≤ ∏ p ∈ s_small, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ k :=
        Finset.prod_nonneg fun p hp ↦ le_trans zero_le_one
          (one_le_inv_one_sub_inv_pow k p (Finset.mem_filter.mp hp).2.two_le)
      have h_nn2 : 0 ≤ ∏ p ∈ D.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ^ k :=
        Finset.prod_nonneg fun p hp ↦ le_trans zero_le_one
          (one_le_inv_one_sub_inv_pow k p (Nat.prime_of_mem_primeFactors hp).two_le)
      exact (h1.trans h2).trans (h3.trans (mul_le_mul h_small_le h_D_le h_nn2 (by positivity)))
    -- Bound `∑ l ∈ L_good, ∑ b ∈ B_R l, tauDiv k b ≤ selbergG s R`
    have h_good_bound : ∑ l ∈ L_good, ∑ b ∈ B_R l, tauDiv k b ≤ selbergG s R := by
      have h_each_l : ∀ l ∈ L_good, ∑ b ∈ B_R l, tauDiv k b ≤ s.selbergTerms l := by
        intro l hl
        simp only [L_good, Finset.mem_filter, Nat.mem_divisors] at hl
        have hlP : l ∣ P := hl.1.1.1
        have hl_pf_pr : ∀ p ∈ l.primeFactors, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
        have h1 := sum_le_prod_of_primeFactors_eq (tauDiv_isMultiplicative k)
          (tauDiv_nonneg k) R l.primeFactors hl_pf_pr (B_R l) (Finset.filter_subset _ _)
          (fun _ hb ↦ (Finset.mem_filter.mp hb).2)
        have h2 : ∏ p ∈ l.primeFactors, ∑ e ∈ Finset.Icc (1 : ℕ) R, tauDiv k (p ^ e) ≤
            ∏ p ∈ l.primeFactors, ((k : ℝ) / ((p : ℝ) - (k : ℝ))) := by
          refine Finset.prod_le_prod (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ tauDiv_nonneg _ _)
            fun p hp ↦ ?_
          have hp_good := hl.2 hp
          have hp_in_P := (Finset.mem_filter.mp hp_good).1
          have hp_pr := (Finset.mem_filter.mp hp_in_P).2
          have hkp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_in_P).1).1
          exact (sum_tauDiv_prime_pow_Icc_le k p R hp_pr).trans
            (inv_one_sub_inv_pow_sub_one_le k p hk_pos hkp)
        have h3 : ∏ p ∈ l.primeFactors, ((k : ℝ) / ((p : ℝ) - (k : ℝ))) = s.selbergTerms l := by
          rw [s.selbergTerms_apply, ← s.prod_primeFactors_nu hlP, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hp_good := hl.2 hp
          rcases Finset.mem_filter.mp hp_good with ⟨hp_in_P, hp_not_D⟩
          have hp_pr := (Finset.mem_filter.mp hp_in_P).2
          have hkp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_in_P).1).1
          have hp2 : 2 < p := lt_of_le_of_lt hk hkp
          have hp_dvd_P : p ∣ P := (Nat.dvd_of_mem_primeFactors hp).trans hlP
          have hp_ndvd_D : ¬ (p ∣ D) := fun hdvd ↦
            hp_not_D (Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, hD_pos.ne'⟩)
          have h_om : omegaCount S P L p = k := by
            rw [← hS_card]
            exact omegaCount_prime_eq_card_of_not_dvd S hP_pos hSL hp_pr hp2 hp_dvd_P hp_ndvd_D
          have h_nup : s.nu p = (k : ℝ) / (p : ℝ) := by
            change (omegaCount S P L p : ℝ) / (p : ℝ) = (k : ℝ) / (p : ℝ)
            rw [h_om]
          rw [h_nup]
          have hp_pos : (0 : ℝ) < (p : ℝ) := by have := hp_pr.pos; positivity
          have hpk_pos : (0 : ℝ) < (p : ℝ) - (k : ℝ) := by
            have : (k : ℝ) < (p : ℝ) := by exact_mod_cast hkp
            linarith
          have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
          have hpk_ne : (p : ℝ) - (k : ℝ) ≠ 0 := hpk_pos.ne'
          field_simp
        exact (h1.trans h2).trans_eq h3
      calc
        ∑ l ∈ L_good, ∑ b ∈ B_R l, tauDiv k b ≤ ∑ l ∈ L_good, s.selbergTerms l :=
          Finset.sum_le_sum h_each_l
        _ ≤ selbergG s R := by
          unfold selbergG
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l hl _ ↦
            (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
    -- Chain harmonic lower bound with `h_factor_sum`
    have h_G_lower : ((L : ℝ) / ((20 * k : ℕ) : ℝ)) ^ k ≤
        ((2 : ℝ) ^ (k * (k + 1)) * ∏ p ∈ D.primeFactors, (1 + B / (p : ℝ))) * selbergG s R := by
      have h_Lq : (L : ℝ) / ((20 * k : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
        have hk20_pos : (0 : ℝ) < ((20 * k : ℕ) : ℝ) := by
          have : 0 < 20 * k := by omega
          positivity
        rw [div_le_div_iff₀ hk20_pos (by norm_num)]
        have hL_r : (L : ℝ) ≤ ((10 * k * q : ℕ) : ℝ) := by exact_mod_cast hL_le_10kq
        push_cast at hL_r ⊢
        linarith
      have h_q_harm : (q : ℝ) / 2 ≤ ∑ m ∈ Finset.Icc (1 : ℕ) M, (1 : ℝ) / (m : ℝ) := by
        have := oresme_harmonic_bound q
        linarith
      have h_pow1 : ((L : ℝ) / ((20 * k : ℕ) : ℝ)) ^ k ≤
          (∑ m ∈ Finset.Icc (1 : ℕ) M, (1 : ℝ) / (m : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (h_Lq.trans h_q_harm) k
      have h_pow2 := harmonic_pow_le_sum_tauDiv k M hM_pos
      have h_nn_good : 0 ≤ ∑ l ∈ L_good, ∑ b ∈ B_R l, tauDiv k b :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ tauDiv_nonneg _ _
      have h_nn_bad_rhs : 0 ≤ (2 : ℝ) ^ (k * (k + 1)) * ∏ p ∈ D.primeFactors, (1 + B / (p : ℝ)) :=
        mul_nonneg (by positivity) (le_trans zero_le_one h_prodD_ge_one)
      exact (h_pow1.trans (h_pow2.trans h_factor_sum)).trans
        (mul_le_mul h_bad_bound h_good_bound h_nn_good h_nn_bad_rhs)
    -- Deduce main term bound `x / selbergG s R ≤ ...`
    have hG_pos : 0 < selbergG s R := lt_of_lt_of_le zero_lt_one (one_le_selbergG s R hR_pos)
    have h_main_bound : (x : ℝ) / selbergG s R ≤
        ((((20 * k : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 1))) * (x : ℝ) / ((L : ℝ) ^ k)) *
          ∏ p ∈ D.primeFactors, (1 + B / (p : ℝ)) := by
      rw [div_le_iff₀ hG_pos]
      have hk20_pos : (0 : ℝ) < ((20 * k : ℕ) : ℝ) ^ k := by
        have : 0 < 20 * k := by omega
        positivity
      rw [div_pow, div_le_iff₀ hk20_pos] at h_G_lower
      have h_mult_x := mul_le_mul_of_nonneg_left h_G_lower (Nat.cast_nonneg x)
      have h_rearr : (x : ℝ) * (L : ℝ) ^ k ≤
          ((((20 * k : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 1))) * (x : ℝ) *
            (∏ p ∈ D.primeFactors, (1 + B / (p : ℝ))) * selbergG s R) :=
        h_mult_x.trans_eq (by ring)
      have h_div_L : (x : ℝ) ≤
          ((((20 * k : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 1))) * (x : ℝ) *
            (∏ p ∈ D.primeFactors, (1 + B / (p : ℝ))) * selbergG s R) / ((L : ℝ) ^ k) :=
        (le_div_iff₀ hL_pos).mpr h_rearr
      calc
        (x : ℝ) ≤ ((((20 * k : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 1))) * (x : ℝ) *
            (∏ p ∈ D.primeFactors, (1 + B / (p : ℝ))) * selbergG s R) / ((L : ℝ) ^ k) := h_div_L
        _ = ((((20 * k : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 1))) * (x : ℝ) / ((L : ℝ) ^ k)) *
            (∏ p ∈ D.primeFactors, (1 + B / (p : ℝ))) * selbergG s R := by ring
    -- Deduce error term bound `R ^ 4 ≤ ...`
    have h_err_bound : (R : ℝ) ^ 4 ≤
        ((((10 * k : ℕ) : ℝ) ^ k) * (x : ℝ) / ((L : ℝ) ^ k)) *
          ∏ p ∈ D.primeFactors, (1 + B / (p : ℝ)) := by
      have hLk_le_R : L ^ k ≤ (10 * k) ^ k * R := by
        calc
          L ^ k ≤ (10 * k * q) ^ k := Nat.pow_le_pow_left hL_le_10kq k
          _ = (10 * k) ^ k * q ^ k := Nat.mul_pow (10 * k) q k
          _ ≤ (10 * k) ^ k * (2 ^ q) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) k)
          _ = (10 * k) ^ k * R := rfl
      have hR4L : R ^ 4 * L ^ k ≤ (10 * k) ^ k * x := by
        calc
          R ^ 4 * L ^ k ≤ R ^ 4 * ((10 * k) ^ k * R) := Nat.mul_le_mul_left _ hLk_le_R
          _ = (10 * k) ^ k * R ^ 5 := by ring
          _ ≤ (10 * k) ^ k * x := Nat.mul_le_mul_left _ hR5_le_x
      have hR4_real : (R : ℝ) ^ 4 ≤ (((10 * k : ℕ) : ℝ) ^ k) * (x : ℝ) / ((L : ℝ) ^ k) := by
        rw [le_div_iff₀ hL_pos]
        exact_mod_cast hR4L
      have h_coeff_nn : 0 ≤ (((10 * k : ℕ) : ℝ) ^ k) * (x : ℝ) / ((L : ℝ) ^ k) := by positivity
      calc
        (R : ℝ) ^ 4 ≤ ((((10 * k : ℕ) : ℝ) ^ k) * (x : ℝ) / ((L : ℝ) ^ k)) * 1 := by
          rw [mul_one]; exact hR4_real
        _ ≤ ((((10 * k : ℕ) : ℝ) ^ k) * (x : ℝ) / ((L : ℝ) ^ k)) *
            ∏ p ∈ D.primeFactors, (1 + B / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left h_prodD_ge_one h_coeff_nn
    -- Combine main term + error term
    have hA_sieve_le : A_sieve ≤ A := le_max_right _ _
    calc
      (N.card : ℝ) ≤ (x : ℝ) / selbergG s R + (R : ℝ) ^ 4 := h_selberg
      _ ≤ ((((20 * k : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (k * (k + 1))) * (x : ℝ) / ((L : ℝ) ^ k)) *
            (∏ p ∈ D.primeFactors, (1 + B / (p : ℝ))) +
          ((((10 * k : ℕ) : ℝ) ^ k) * (x : ℝ) / ((L : ℝ) ^ k)) *
            (∏ p ∈ D.primeFactors, (1 + B / (p : ℝ))) :=
          add_le_add h_main_bound h_err_bound
      _ = (A_sieve * (x : ℝ) / ((L : ℝ) ^ k)) * ∏ p ∈ D.primeFactors, (1 + B / (p : ℝ)) := by
          dsimp only [A_sieve]
          ring
      _ ≤ (A * (x : ℝ) / ((L : ℝ) ^ k)) * ∏ p ∈ D.primeFactors, (1 + B / (p : ℝ)) := by
          have h_prod_nn : 0 ≤ ∏ p ∈ D.primeFactors, (1 + B / (p : ℝ)) :=
            le_trans zero_le_one h_prodD_ge_one
          refine mul_le_mul_of_nonneg_right ?_ h_prod_nn
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hA_sieve_le (Nat.cast_nonneg x)) hL_pos.le
