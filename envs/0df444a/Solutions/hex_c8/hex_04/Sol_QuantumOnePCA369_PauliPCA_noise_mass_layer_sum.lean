-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.noise_mass_layer_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:00:08.424508+00:00
-- url     : https://prove2.me/submissions/9be30a5a-ec82-41a3-860c-ea7f60d37874

import Mathlib
namespace QuantumOnePCA369.PauliPCA.NSaux
theorem noise_mass_sum (lam k η : ℝ) (L : ℕ) (hlam : 0 < lam) (hk : 0 < k)
    (τ : (ℓ : ℕ) → (Fin ℓ → ZMod 2) → ℝ) (sel : (ℓ : ℕ) → Finset (Fin ℓ → ZMod 2))
    (hτ : ∀ ℓ s, 0 ≤ τ ℓ s) (hsum : ∀ ℓ, ∑ s, τ ℓ s ≤ η) :
    ∑ ℓ ∈ Finset.range L, ∑ s ∈ sel ℓ, τ ℓ s / (lam * k) ≤ L * η / (lam * k) := by
  have hlayer : ∀ ℓ, ∑ s ∈ sel ℓ, τ ℓ s / (lam * k) ≤ η / (lam * k) := by
    intro ℓ
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun s _ _ => hτ ℓ s)).trans (hsum ℓ)
  calc ∑ ℓ ∈ Finset.range L, ∑ s ∈ sel ℓ, τ ℓ s / (lam * k)
      ≤ ∑ _ℓ ∈ Finset.range L, η / (lam * k) := Finset.sum_le_sum fun ℓ _ => hlayer ℓ
    _ = L * η / (lam * k) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
end QuantumOnePCA369.PauliPCA.NSaux
theorem solution :
    ∀ (lam k η : ℝ) (L : ℕ), 0 < lam → 0 < k → ∀ (τ : (ℓ : ℕ) → (Fin ℓ → ZMod 2) → ℝ) (sel : (ℓ : ℕ) → Finset (Fin ℓ → ZMod 2)), (∀ ℓ s, 0 ≤ τ ℓ s) → (∀ ℓ, ∑ s, τ ℓ s ≤ η) → ∑ ℓ ∈ Finset.range L, ∑ s ∈ sel ℓ, τ ℓ s / (lam * k) ≤ L * η / (lam * k) := by
  intro lam k η L hlam hk τ sel hτ hsum
  exact QuantumOnePCA369.PauliPCA.NSaux.noise_mass_sum lam k η L hlam hk τ sel hτ hsum
