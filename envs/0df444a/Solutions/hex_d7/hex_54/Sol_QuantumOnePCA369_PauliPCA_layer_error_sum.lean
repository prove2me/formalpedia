-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.layer_error_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:47:03.146124+00:00
-- url     : https://prove2.me/submissions/69e079e8-5f90-4369-bb78-8b60156fdca8

import Mathlib
namespace QuantumOnePCA369.PauliPCA.SMaux
theorem ratio_bound (k p : ℝ) (ℓ : ℕ) (hk : 0 < k) (hp : 0 < p) :
    24 * k / (3 * k * (p ^ 2 + p / 2 ^ ℓ)) ≤ 8 * 2 ^ ℓ / p ^ 2 := by
  have h2 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have h2p : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hden : 0 < p ^ 2 + p / 2 ^ ℓ := by positivity
  have e : 24 * k / (3 * k * (p ^ 2 + p / 2 ^ ℓ)) = 8 / (p ^ 2 + p / 2 ^ ℓ) := by
    field_simp; ring
  rw [e, div_le_div_iff₀ hden (by positivity)]
  have : p ^ 2 ≤ 2 ^ ℓ * (p ^ 2 + p / 2 ^ ℓ) := by
    have h3 : 2 ^ ℓ * (p ^ 2 + p / 2 ^ ℓ) = 2 ^ ℓ * p ^ 2 + p := by field_simp
    rw [h3]; nlinarith [sq_nonneg p]
  nlinarith
theorem summed_proxy {S : Type*} [Fintype S] (k p : ℝ) (ℓ : ℕ) (hk : 0 ≤ k) (hp : 0 < p)
    (hS : Fintype.card S = 2 ^ ℓ) (t : S → ℝ) (ht : ∀ s, 0 ≤ t s) (hsum : ∑ s, t s ≤ 1) :
    ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s), 3 * k * (t s ^ 2 + t s / 2 ^ ℓ) / t s
      ≤ 6 * k := by
  have h2p : (0 : ℝ) < 2 ^ ℓ := by positivity
  have e : ∀ s ∈ Finset.univ.filter (fun s => p ≤ t s),
      3 * k * (t s ^ 2 + t s / 2 ^ ℓ) / t s = 3 * k * (t s + 1 / 2 ^ ℓ) := by
    intro s hs
    have hts : 0 < t s := hp.trans_le (Finset.mem_filter.1 hs).2
    field_simp
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s), t s ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun s _ _ => ht s)).trans hsum
  have h2 : ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s), (1 : ℝ) / 2 ^ ℓ ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter (fun s => p ≤ t s)).card : ℝ) ≤ 2 ^ ℓ := by
      have := Finset.card_filter_le (Finset.univ : Finset S) (fun s => p ≤ t s)
      rw [Finset.card_univ, hS] at this
      exact_mod_cast this
    rw [mul_one_div, div_le_one h2p]
    exact hc
  nlinarith
end QuantumOnePCA369.PauliPCA.SMaux
namespace QuantumOnePCA369.PauliPCA.L37aux
theorem layer_error_sum {S : Type*} [Fintype S] (k p L M : ℝ) (ℓ : ℕ) (hk : 0 ≤ k) (hp : 0 < p)
    (hL : 0 ≤ L) (hM : 0 < M) (hS : Fintype.card S = 2 ^ ℓ) (t e : S → ℝ) (ht : ∀ s, 0 ≤ t s)
    (hsum : ∑ s, t s ≤ 1) (he0 : ∀ s, 0 ≤ e s)
    (he : ∀ s, p ≤ t s → e s ≤ 12 * Real.sqrt (2 * (3 * k * (t s ^ 2 + t s / 2 ^ ℓ)) * L / M)) :
    ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s), e s ^ 2 / t s ≤ 1728 * k * L / M := by
  have hterm : ∀ s ∈ Finset.univ.filter (fun s => p ≤ t s),
      e s ^ 2 / t s ≤ (288 * L / M) * (3 * k * (t s ^ 2 + t s / 2 ^ ℓ) / t s) := by
    intro s hs
    have hps := (Finset.mem_filter.1 hs).2
    have hts : 0 < t s := hp.trans_le hps
    have hb : 0 ≤ 3 * k * (t s ^ 2 + t s / 2 ^ ℓ) := by positivity
    have hsq : e s ^ 2 ≤ 288 * (3 * k * (t s ^ 2 + t s / 2 ^ ℓ)) * L / M := by
      have h1 := he s hps
      have h2 : e s ^ 2 ≤ (12 * Real.sqrt (2 * (3 * k * (t s ^ 2 + t s / 2 ^ ℓ)) * L / M)) ^ 2 :=
        pow_le_pow_left₀ (he0 s) h1 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
      linarith [show (12 : ℝ) ^ 2 * (2 * (3 * k * (t s ^ 2 + t s / 2 ^ ℓ)) * L / M)
        = 288 * (3 * k * (t s ^ 2 + t s / 2 ^ ℓ)) * L / M by ring]
    calc e s ^ 2 / t s ≤ 288 * (3 * k * (t s ^ 2 + t s / 2 ^ ℓ)) * L / M / t s :=
          div_le_div_of_nonneg_right hsq hts.le
      _ = (288 * L / M) * (3 * k * (t s ^ 2 + t s / 2 ^ ℓ) / t s) := by
          field_simp
  calc ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s), e s ^ 2 / t s
      ≤ ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s),
          (288 * L / M) * (3 * k * (t s ^ 2 + t s / 2 ^ ℓ) / t s) := Finset.sum_le_sum hterm
    _ = (288 * L / M) * ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s),
          3 * k * (t s ^ 2 + t s / 2 ^ ℓ) / t s := by rw [Finset.mul_sum]
    _ ≤ (288 * L / M) * (6 * k) := by
          apply mul_le_mul_of_nonneg_left (SMaux.summed_proxy k p ℓ hk hp hS t ht hsum)
          positivity
    _ = 1728 * k * L / M := by ring
end QuantumOnePCA369.PauliPCA.L37aux
theorem solution :
    ∀ {S : Type} [Fintype S] (k p L M : ℝ) (ℓ : ℕ), 0 ≤ k → 0 < p → 0 ≤ L → 0 < M → Fintype.card S = 2 ^ ℓ → ∀ (t e : S → ℝ), (∀ s, 0 ≤ t s) → ∑ s, t s ≤ 1 → (∀ s, 0 ≤ e s) → (∀ s, p ≤ t s → e s ≤ 12 * Real.sqrt (2 * (3 * k * (t s ^ 2 + t s / 2 ^ ℓ)) * L / M)) → ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s), e s ^ 2 / t s ≤ 1728 * k * L / M := by
  intro S _ k p L M ℓ hk hp hL hM hS t e ht hsum he0 he
  exact QuantumOnePCA369.PauliPCA.L37aux.layer_error_sum k p L M ℓ hk hp hL hM hS t e ht hsum he0 he
