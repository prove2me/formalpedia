-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.theorem_3_eq7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:57:14.866586+00:00
-- url     : https://prove2.me/submissions/23cec657-bb2d-440b-a7ad-03640359abfb

import Mathlib
import Definitions.hex_28.hex_e7.Def_ExtremalForrelation_Nonadaptive_Instance
import Theorems.hex_d9.hex_68.Thm_ExtremalForrelation_Nonadaptive_lemma_6
import Theorems.hex_f7.hex_06.Thm_ExtremalForrelation_Nonadaptive_tv_muK_rhoK_le_of_good

open Classical
namespace ExtremalForrelation.Nonadaptive.Eq7Aux
open ExtremalForrelation.Nonadaptive

lemma uavg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    uavg α f ≤ uavg α g := by
  unfold uavg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (by positivity)

lemma uavg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ uavg α f := by
  unfold uavg; exact div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (by positivity)

lemma uavg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    uavg α (fun a => f a + g a) = uavg α f + uavg α g := by
  unfold uavg; rw [Finset.sum_add_distrib, add_div]

lemma uavg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    uavg α (fun a => f a - g a) = uavg α f - uavg α g := by
  unfold uavg; rw [Finset.sum_sub_distrib, sub_div]

lemma uavg_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uavg α (fun a => c * f a) = c * uavg α f := by
  unfold uavg; rw [← Finset.mul_sum, mul_div_assoc]

lemma uavg_one_le {α : Type*} [Fintype α] : uavg α (fun _ => (1 : ℝ)) ≤ 1 := by
  unfold uavg
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · simp [h]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [div_self (by positivity)]

lemma uavg_one_of_nonempty {α : Type*} [Fintype α] [Nonempty α] :
    uavg α (fun _ => (1 : ℝ)) = 1 := by
  unfold uavg
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [div_self (by have := Fintype.card_pos (α := α); positivity)]

/-- The probabilities of the values of a function under the uniform law sum to 1. -/
lemma sum_uprob_eq_one {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] (F : α → β) :
    ∑ b, uprob (fun a => F a = b) = 1 := by
  unfold uprob uavg
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rw [div_self (by have := Fintype.card_pos (α := α); positivity)]

lemma uprob_nonneg {α : Type*} [Fintype α] (P : α → Prop) : 0 ≤ uprob P := by
  unfold uprob; exact uavg_nonneg (fun a => by split_ifs <;> norm_num)

/-- Swap a finite sum with a uniform average. -/
lemma sum_uavg {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    ∑ b, uavg α (fun a => f a b) = uavg α (fun a => ∑ b, f a b) := by
  unfold uavg; rw [← Finset.sum_div, Finset.sum_comm]

lemma tv_nonneg {α : Type*} [Fintype α] (μ ν : α → ℝ) : 0 ≤ tv μ ν := by
  unfold tv; exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun a _ => abs_nonneg _))

lemma tv_triangle {α : Type*} [Fintype α] (μ ν ρ : α → ℝ) : tv μ ν ≤ tv μ ρ + tv ν ρ := by
  unfold tv
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro a _
  calc |μ a - ν a| = |(μ a - ρ a) - (ν a - ρ a)| := by ring_nf
    _ ≤ |μ a - ρ a| + |ν a - ρ a| := abs_sub _ _

lemma tv_le_one {α : Type*} [Fintype α] (μ ν : α → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμ1 : ∑ a, μ a ≤ 1) (hν1 : ∑ a, ν a ≤ 1) : tv μ ν ≤ 1 := by
  unfold tv
  have : ∑ a, |μ a - ν a| ≤ ∑ a, (μ a + ν a) := by
    apply Finset.sum_le_sum; intro a _
    rw [abs_le]; constructor <;> linarith [hμ a, hν a]
  rw [Finset.sum_add_distrib] at this
  linarith

lemma muKP_nonneg {n : ℕ} (Q : Finset (V n)) (s : ZMod 2) (K : Submodule (ZMod 2) (V n))
    (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) (τ : Transcript Q) : 0 ≤ muKP Q s K π τ :=
  uprob_nonneg _

lemma muK_nonneg {n : ℕ} (Q : Finset (V n)) (s : ZMod 2) (K : Submodule (ZMod 2) (V n))
    (τ : Transcript Q) : 0 ≤ muK Q s K τ :=
  uavg_nonneg (fun π => muKP_nonneg Q s K π τ)

lemma sum_muK_le {n : ℕ} (Q : Finset (V n)) (s : ZMod 2) (K : Submodule (ZMod 2) (V n)) :
    ∑ τ, muK Q s K τ ≤ 1 := by
  unfold muK
  rw [sum_uavg]
  have : ∀ π : (V n ⧸ K) ≃ (V n ⧸ orth K), ∑ τ, muKP Q s K π τ = 1 := fun π => by
    unfold muKP; exact sum_uprob_eq_one _
  simp_rw [this]
  exact uavg_one_le

lemma mu_nonneg {n : ℕ} (Q : Finset (V n)) (s : ZMod 2) (τ : Transcript Q) : 0 ≤ mu Q s τ :=
  uavg_nonneg (fun K => muK_nonneg Q s K.1 τ)

lemma sum_mu_le {n : ℕ} (Q : Finset (V n)) (s : ZMod 2) : ∑ τ, mu Q s τ ≤ 1 := by
  unfold mu
  rw [sum_uavg]
  calc uavg (Grass n) (fun K => ∑ τ, muK Q s K.1 τ) ≤ uavg (Grass n) (fun _ => (1 : ℝ)) :=
        uavg_mono (fun K => sum_muK_le Q s K.1)
    _ ≤ 1 := uavg_one_le

lemma tv_mu_le_uavg {n : ℕ} (Q : Finset (V n)) :
    tv (mu Q 0) (mu Q 1) ≤ uavg (Grass n) (fun K => tv (muK Q 0 K.1) (muK Q 1 K.1)) := by
  unfold tv mu
  rw [uavg_const_mul, ← sum_uavg]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro τ _
  rw [← uavg_sub]
  unfold uavg
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card (Grass n) : ℝ))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

end ExtremalForrelation.Nonadaptive.Eq7Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Eq7Aux in
theorem solution : ∀ n : ℕ, 4 ∣ n → ∀ (Q : Finset (V n)) (r : ℕ), 1 ≤ r → r < n / 2 →
      tv (mu Q 0) (mu Q 1) ≤
        2 * (Nat.choose Q.card (r + 2) : ℝ) * (((2 : ℝ) ^ (n / 2))⁻¹) ^ (r + 1) +
          2 * (4 : ℝ) ^ (r + 1) * Q.card / 2 ^ (n / 2) := by
  intro n hn Q r hr1 hrm
  set B1 : ℝ := 2 * (Nat.choose Q.card (r + 2) : ℝ) * (((2 : ℝ) ^ (n / 2))⁻¹) ^ (r + 1) with hB1
  set B2 : ℝ := 2 * (4 : ℝ) ^ (r + 1) * Q.card / 2 ^ (n / 2) with hB2
  have hB1nn : 0 ≤ B1 := by positivity
  have hB2nn : 0 ≤ B2 := by positivity
  have htv1 : tv (mu Q 0) (mu Q 1) ≤ 1 :=
    tv_le_one _ _ (mu_nonneg Q 0) (mu_nonneg Q 1) (sum_mu_le Q 0) (sum_mu_le Q 1)
  by_cases hq : (Q.card : ℝ) ≤ (2 : ℝ) ^ (n / 2) / (2 * 4 ^ (r + 1))
  · -- pointwise bound on tv(μ₀(·|K), μ₁(·|K))
    have hpt : ∀ K : Grass n, tv (muK Q 0 K.1) (muK Q 1 K.1) ≤
        (1 - (if IsGood Q r K.1 then 1 else 0)) + B2 := by
      intro K
      by_cases hg : IsGood Q r K.1
      · rw [if_pos hg, sub_self, zero_add]
        have h0 := tv_muK_rhoK_le_of_good hn Q K.1 K.2 r hr1 hg hq 0
        have h1 := tv_muK_rhoK_le_of_good hn Q K.1 K.2 r hr1 hg hq 1
        calc tv (muK Q 0 K.1) (muK Q 1 K.1)
            ≤ tv (muK Q 0 K.1) (rhoK Q K.1) + tv (muK Q 1 K.1) (rhoK Q K.1) :=
              tv_triangle _ _ _
          _ ≤ (4 : ℝ) ^ (r + 1) * Q.card / 2 ^ (n / 2) + (4 : ℝ) ^ (r + 1) * Q.card / 2 ^ (n / 2) :=
              add_le_add h0 h1
          _ = B2 := by rw [hB2]; ring
      · rw [if_neg hg, sub_zero]
        have := tv_le_one _ _ (muK_nonneg Q 0 K.1) (muK_nonneg Q 1 K.1) (sum_muK_le Q 0 K.1)
          (sum_muK_le Q 1 K.1)
        linarith
    have h6 := lemma_6 hn Q r hr1 hrm
    have hav : uavg (Grass n) (fun K => tv (muK Q 0 K.1) (muK Q 1 K.1)) ≤ B1 + B2 := by
      refine (uavg_mono hpt).trans ?_
      rw [uavg_add, uavg_sub]
      have hc : uavg (Grass n) (fun _ : Grass n => B2) ≤ B2 := by
        have := uavg_const_mul (α := Grass n) B2 (fun _ => (1 : ℝ))
        simp only [mul_one] at this
        rw [this]
        exact mul_le_of_le_one_right hB2nn uavg_one_le
      have hp : uavg (Grass n) (fun K : Grass n => if IsGood Q r K.1 then (1 : ℝ) else 0) =
          uprob (fun K : Grass n => IsGood Q r K.1) := rfl
      rw [hp]
      have := uavg_one_le (α := Grass n)
      linarith
    exact (tv_mu_le_uavg Q).trans hav
  · push Not at hq
    have : 1 < B2 := by
      rw [hB2]
      have hpos : (0 : ℝ) < 2 * 4 ^ (r + 1) := by positivity
      rw [div_lt_iff₀ hpos] at hq
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
