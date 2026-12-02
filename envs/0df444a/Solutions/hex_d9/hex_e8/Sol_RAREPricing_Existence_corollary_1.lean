-- Prove2me | solution 1 for RAREPricing.Existence.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:18:39.103374+00:00
-- url     : https://prove2.me/submissions/4cba4895-51a5-45fa-9c55-9970cd8a9b06

import Mathlib
import Definitions.hex_b1.hex_bc.Def_RAREPricing_Existence_Model
import Theorems.hex_9b.hex_d4.Thm_RAREPricing_Existence_observation_4
import Theorems.hex_a4.hex_b5.Thm_RAREPricing_Existence_theorem_1
import Theorems.hex_85.hex_dc.Thm_RAREPricing_Existence_lemma_5
import Theorems.hex_2b.hex_05.Thm_RAREPricing_Existence_lemma_6

section
namespace RAREPricing.Dev.Thm1

open RAREPricing.Existence

variable {n m : ℕ}

lemma bmin_pos (M : Market n m) : 0 < M.bmin := by
  unfold Market.bmin
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (⟨⟨0, M.one_le_n⟩, Finset.mem_univ _⟩ :
    (Finset.univ : Finset (Fin n)).Nonempty) M.b
  rw [hi]; exact M.b_pos i

lemma B_pos (M : Market n m) : 0 < M.totalBudget := by
  unfold Market.totalBudget
  exact Finset.sum_pos (fun i _ => M.b_pos i) ⟨⟨0, M.one_le_n⟩, Finset.mem_univ _⟩

lemma nu_pos (M : Market n m) (s : Setting) : 0 < nu M s := by
  cases s
  · simp [nu]
  · have := M.one_le_n
    simp only [nu]; exact_mod_cast this

lemma beta_pos (M : Market n m) (s : Setting) : 0 < beta M s := by
  cases s
  · exact B_pos M
  · exact bmin_pos M

lemma kappa_pos (M : Market n m) (s : Setting) : 0 < kappa M s := by
  unfold kappa
  exact div_pos (B_pos M) (mul_pos (nu_pos M s) (beta_pos M s))

lemma kappa_mul (M : Market n m) (s : Setting) :
    kappa M s * (nu M s * beta M s) = M.totalBudget := by
  unfold kappa
  have := (mul_pos (nu_pos M s) (beta_pos M s)).ne'
  rw [div_mul_cancel₀ _ this]

lemma totalRevA_eq (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsAllocationRule M s A)
    (p : Fin m → ℝ) (hp : p ∈ scaledSimplex m (beta M s)) :
    totalRevA A p = nu M s * beta M s := by
  have hp0 : 0 ≤ p := fun j => hp.1 j
  have h := (observation_4 M s p hp0 (A p) (hA p hp0)).2.1 (by rw [hp.2])
  unfold totalRevA totalRevenue
  have : ∀ j, revenue p (A p) j = nu M s * p j := h.2
  simp_rw [this]
  rw [← Finset.mul_sum, hp.2]

end RAREPricing.Dev.Thm1

namespace RAREPricing.Existence

open RAREPricing.Dev.Thm1

end RAREPricing.Existence
end

section
namespace RAREPricing.Dev.Cor1

open RAREPricing.Existence RAREPricing.Dev.Thm1

variable {n m : ℕ}

lemma rare_exists (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsContinuousAllocationRule M s A) :
    ∃ p : Fin m → ℝ, IsRARE A 0 (kappa M s) p ∧ totalRevA A p = M.totalBudget / kappa M s := by
  have h5 : ∀ k, ∃ ρ σ : ℝ, IsSecurityPair M s k ρ σ := fun k => lemma_5 M s k
  choose ρ σ hsec using h5
  have h6 : ∀ k, ∃ L : ℝ, IsOverpricingBound M s k (ρ k) (σ k) L :=
    fun k => lemma_6 M s k (ρ k) (σ k) (hsec k)
  choose L hover using h6
  obtain ⟨p, hp, _, hmain⟩ := theorem_1 M s A hA ρ σ L hsec hover
  have hp0 : 0 ≤ p := fun j => hp.1 j
  refine ⟨p, ⟨hp0, ?_⟩, ?_⟩
  · intro j qj hqj
    obtain ⟨r, hr, ⟨h1, h2⟩, h3⟩ := hmain j qj hqj
    refine ⟨r, fun k hk => (hp.1 k).trans (hr k hk).1, ?_, ?_⟩
    · rw [add_zero, ← h2]; exact h1
    · intro k hk
      exact (h3 k hk).2.trans (h3 k hk).1
  · rw [totalRevA_eq M s A hA.1 p hp]
    have := kappa_mul M s
    have hne := (mul_pos (nu_pos M s) (beta_pos M s)).ne'
    have hk := (kappa_pos M s).ne'
    field_simp
    nlinarith [this]

end RAREPricing.Dev.Cor1

namespace RAREPricing.Existence

open RAREPricing.Dev.Cor1 RAREPricing.Dev.Thm1

theorem chk_corollary_1 {n m : ℕ} (M : Market n m) :
    (∀ A : (Fin m → ℝ) → (Fin n → Fin m → ℝ), IsContinuousAllocationRule M .rivalrous A →
      ∃ p : Fin m → ℝ, IsRARE A 0 1 p ∧ totalRevA A p = M.totalBudget / 1) ∧
    (∀ A : (Fin m → ℝ) → (Fin n → Fin m → ℝ), IsContinuousAllocationRule M .nonrivalrous A →
      ∃ p : Fin m → ℝ, IsRARE A 0 (M.bavg / M.bmin) p ∧
        totalRevA A p = M.totalBudget / (M.bavg / M.bmin)) := by
  constructor
  · intro A hA
    have h : kappa M .rivalrous = 1 := by simp [kappa, nu, beta, (B_pos M).ne']
    have := rare_exists M .rivalrous A hA
    rwa [h] at this
  · intro A hA
    have h : kappa M .nonrivalrous = M.bavg / M.bmin := by
      have := (bmin_pos M).ne'
      have hn : (n : ℝ) ≠ 0 := by
        have := M.one_le_n; positivity
      simp only [kappa, nu, beta, Market.bavg]
      field_simp
    have := rare_exists M .nonrivalrous A hA
    rwa [h] at this

end RAREPricing.Existence
end

theorem solution : type_of% @RAREPricing.Existence.chk_corollary_1 := @RAREPricing.Existence.chk_corollary_1
