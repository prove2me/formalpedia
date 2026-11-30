-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.tv_muK_rhoK_le_of_good
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:58:25.831359+00:00
-- url     : https://prove2.me/submissions/4703bc3f-5fb3-45d7-a4aa-fbf94bea27bd

import Mathlib
import Definitions.hex_05.hex_70.Def_ExtremalForrelation_Nonadaptive_Pinning
import Theorems.hex_86.hex_6b.Thm_ExtremalForrelation_Nonadaptive_lemma_7
import Theorems.hex_4b.hex_d1.Thm_ExtremalForrelation_Nonadaptive_lemma_8
import Theorems.hex_7f.hex_13.Thm_ExtremalForrelation_Nonadaptive_lemma_9
import Theorems.hex_db.hex_b8.Thm_ExtremalForrelation_Nonadaptive_lemma_11

open Classical
namespace ExtremalForrelation.Nonadaptive.TvGoodAux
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

lemma rhoKP_nonneg {n : ℕ} (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) (τ : Transcript Q) : 0 ≤ rhoKP Q K π τ := uprob_nonneg _

lemma rhoK_nonneg {n : ℕ} (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (τ : Transcript Q) : 0 ≤ rhoK Q K τ := uavg_nonneg (fun π => rhoKP_nonneg Q K π τ)

lemma sum_rhoK_le {n : ℕ} (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n)) :
    ∑ τ, rhoK Q K τ ≤ 1 := by
  unfold rhoK
  rw [sum_uavg]
  have : ∀ π : (V n ⧸ K) ≃ (V n ⧸ orth K), ∑ τ, rhoKP Q K π τ = 1 := fun π => by
    unfold rhoKP; exact sum_uprob_eq_one _
  simp_rw [this]
  exact uavg_one_le

/-- If `ρ(τ | K) = 0` then `μ_s(τ | K) = 0`. -/
lemma muK_eq_zero_of_rhoK {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (s : ZMod 2) (τ : Transcript Q)
    (h0 : rhoK Q K τ = 0) : muK Q s K τ = 0 := by
  have hall : ∀ π, rhoKP Q K π τ = 0 := by
    intro π
    unfold rhoK uavg at h0
    have hcard : (0 : ℝ) < Fintype.card ((V n ⧸ K) ≃ (V n ⧸ orth K)) := by
      have : 0 < Fintype.card ((V n ⧸ K) ≃ (V n ⧸ orth K)) := Fintype.card_pos_iff.2 ⟨π⟩
      exact_mod_cast this
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun π _ => rhoKP_nonneg Q K π τ)).1 h0 π
        (Finset.mem_univ _)
    · linarith
  unfold muK uavg
  have : ∀ π, muKP Q s K π τ = 0 := by
    intro π
    have h7 := (lemma_7 hn Q K hK π).2.2.2 τ
    have h8 := (lemma_8 hn Q K hK s π).2.2.2.2 τ
    rw [hall π] at h7
    have hnc : ¬ Compat Q K π τ := by
      intro hc; rw [if_pos hc, mul_one] at h7
      exact absurd h7.symm (by positivity)
    rw [h8, if_neg (fun hcs => hnc hcs.1), mul_zero]
  simp [this]

end ExtremalForrelation.Nonadaptive.TvGoodAux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.TvGoodAux in
theorem solution {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n))
    (K : Submodule (ZMod 2) (V n)) (hK : Module.finrank (ZMod 2) K = n / 2) (r : ℕ) (hr : 1 ≤ r)
    (hgood : IsGood Q r K) (hq : (Q.card : ℝ) ≤ (2 : ℝ) ^ (n / 2) / (2 * 4 ^ (r + 1)))
    (s : ZMod 2) :
    tv (muK Q s K) (rhoK Q K) ≤ (4 : ℝ) ^ (r + 1) * Q.card / 2 ^ (n / 2) := by
  set M : ℝ := (2 : ℝ) ^ (n / 2) with hM
  have hMpos : 0 < M := by positivity
  set c : ℝ := (4 : ℝ) ^ (r + 1) / M with hc
  have hcpos : 0 < c := by positivity
  set q : ℝ := (Q.card : ℝ) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hqc : q * c ≤ 1 / 2 := by
    rw [hc, mul_div_assoc', div_le_iff₀ hMpos]
    have h2 : (0 : ℝ) < 2 * 4 ^ (r + 1) := by positivity
    rw [le_div_iff₀ h2] at hq
    nlinarith
  -- (14): Σ |μ − ρ| = Σ ρ |L − 1|
  have h14 : ∑ τ, |muK Q s K τ - rhoK Q K τ| = ∑ τ, rhoK Q K τ * |Lratio Q K s τ - 1| := by
    apply Finset.sum_congr rfl; intro τ _
    rcases (rhoK_nonneg Q K τ).lt_or_eq with hpos | h0
    · unfold Lratio
      rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, mul_sub, mul_div_cancel₀ _ hpos.ne',
        mul_one]
    · rw [← h0, muK_eq_zero_of_rhoK hn Q K hK s τ h0.symm]; simp
  have h9 := lemma_9 hn Q K hK s
  -- bound the matching sum
  have hFq : ((Fset Q K).card : ℝ) ≤ q := by
    rw [hqdef]; exact_mod_cast Finset.card_image_le
  have hGq : ((Gset Q K).card : ℝ) ≤ q := by
    rw [hqdef]; exact_mod_cast Finset.card_image_le
  set β : ℝ := ((Fset Q K).card : ℝ) * (Gset Q K).card * c ^ 2 with hβ
  have hβnn : 0 ≤ β := by positivity
  have hββ : β ≤ (q * c) ^ 2 := by
    rw [hβ, mul_pow]
    have : ((Fset Q K).card : ℝ) * (Gset Q K).card ≤ q ^ 2 := by
      rw [sq]; exact mul_le_mul hFq hGq (by positivity) hq0
    nlinarith [sq_nonneg c]
  have hqc2 : (q * c) ^ 2 ≤ 1 / 4 := by
    have := mul_nonneg hq0 hcpos.le
    nlinarith
  have hβ1 : β < 1 := by linarith
  have hq' : (Q.card : ℝ) ≤ (2 : ℝ) ^ (n / 2) / 2 ^ (r + 3) := by
    refine hq.trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpt : ∀ τ, rhoK Q K τ * sumSqMatchProb Q K (pinGraph Q K τ) ≤
      rhoK Q K τ * (2 * (q * c) ^ 2) := by
    intro τ
    rcases (rhoK_nonneg Q K τ).lt_or_eq with hpos | h0
    · apply mul_le_mul_of_nonneg_left _ hpos.le
      have h11 := lemma_11 hn Q K hK r hr hgood τ hpos hq' hβ1
      refine h11.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    · rw [← h0]; simp
  have hsum : ∑ τ, rhoK Q K τ * sumSqMatchProb Q K (pinGraph Q K τ) ≤ 2 * (q * c) ^ 2 := by
    calc ∑ τ, rhoK Q K τ * sumSqMatchProb Q K (pinGraph Q K τ)
        ≤ ∑ τ, rhoK Q K τ * (2 * (q * c) ^ 2) := Finset.sum_le_sum (fun τ _ => hpt τ)
      _ = (∑ τ, rhoK Q K τ) * (2 * (q * c) ^ 2) := by rw [Finset.sum_mul]
      _ ≤ 1 * (2 * (q * c) ^ 2) := by
          apply mul_le_mul_of_nonneg_right (sum_rhoK_le Q K) (by positivity)
      _ = 2 * (q * c) ^ 2 := one_mul _
  have hsq : Real.sqrt (2 * (q * c) ^ 2) ≤ 2 * (q * c) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (q * c)]
  unfold tv
  rw [h14]
  have hfin : ∑ τ, rhoK Q K τ * |Lratio Q K s τ - 1| ≤ 2 * (q * c) :=
    h9.trans ((Real.sqrt_le_sqrt hsum).trans hsq)
  have : (4 : ℝ) ^ (r + 1) * Q.card / 2 ^ (n / 2) = q * c := by
    rw [hqdef, hc, hM]; ring
  rw [this]
  linarith
