-- Prove2me | solution 1 for RandQLDPCGV.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:00:53.933698+00:00
-- url     : https://prove2.me/submissions/9a10b7d0-a2c5-495d-bdad-c50094613451

import Mathlib
import Definitions.hex_b2.hex_12.Def_RandQLDPCGV_AEL

open RandQLDPCGV
/-- Lemma 5.6 (arXiv:2610.02648v1, p. 23): let `G` be a `∆`-regular bipartite graph on `[n] ∪ [n]`
with the expander mixing property for `λ`, and `0 ≤ τ < α ≤ 1`. If `f : E → M` has
`|Supp_V(f)| ≤ τn` and every nonzero left view `f|_u` has weight at least `α∆`, then
`|Supp_U(f)| ≤ β(τ) n`, `β(τ) = λ²τ/(α − τ)²`. -/
theorem solution {n Δ : ℕ} {M : Type*} [Zero M] (nbr : Fin n × Fin Δ → Fin n)
    (hreg : RandQLDPCGV.IsRightRegular nbr) (lam : ℝ) (hmix : HasMixing nbr lam)
    (τ α : ℝ) (hτ : 0 ≤ τ) (hτα : τ < α) (hα : α ≤ 1) (f : Fin n × Fin Δ → M)
    (hV : ((rightSupp nbr f).card : ℝ) ≤ τ * n)
    (hU : ∀ u, (∃ j, f (u, j) ≠ 0) → α * Δ ≤ (leftViewWt f u : ℝ)) :
    ((leftSupp f).card : ℝ) ≤ lam ^ 2 * τ / (α - τ) ^ 2 * n := by
  classical
  set A := leftSupp f with hA
  set B := rightSupp nbr f with hB
  have hατ : 0 < α - τ := by linarith
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  -- `Δ = 0`: there are no edges, so the left support is empty
  rcases Nat.eq_zero_or_pos Δ with hΔ | hΔ
  · subst hΔ
    have hAe : A = ∅ := by
      rw [hA]
      unfold leftSupp
      ext u
      simp
    rw [hAe, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (α - τ) ^ 2 := sq_nonneg _
    positivity
  have hΔR : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  -- every nonzero edge label lies between `A` and `B`
  have hE : α * Δ * A.card ≤ (edgeCount nbr A B : ℝ) := by
    have hsub : (Finset.univ.filter fun e : Fin n × Fin Δ => f e ≠ 0) ⊆
        (Finset.univ.filter fun e : Fin n × Fin Δ => e.1 ∈ A ∧ nbr e ∈ B) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      constructor
      · simp only [hA, leftSupp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e.2, he⟩
      · simp only [hB, rightSupp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e, rfl, he⟩
    have hcard : ((Finset.univ.filter fun e : Fin n × Fin Δ => f e ≠ 0).card : ℝ)
        = ∑ u, (leftViewWt f u : ℝ) := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold leftViewWt
      rw [Finset.card_filter]
      push_cast
      rfl
    have hsumA : α * Δ * A.card ≤ ∑ u, (leftViewWt f u : ℝ) := by
      calc α * Δ * A.card = ∑ _u ∈ A, α * Δ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ u ∈ A, (leftViewWt f u : ℝ) := by
            apply Finset.sum_le_sum
            intro u hu
            apply hU u
            simpa [hA, leftSupp] using hu
        _ ≤ ∑ u, (leftViewWt f u : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun u _ _ => Nat.cast_nonneg _
    have hle : ((Finset.univ.filter fun e : Fin n × Fin Δ => f e ≠ 0).card : ℝ)
        ≤ (edgeCount nbr A B : ℝ) := by
      unfold edgeCount
      exact_mod_cast Finset.card_le_card hsub
    linarith
  -- the expander mixing property
  have hmixAB := hmix A B
  have hup : (edgeCount nbr A B : ℝ) ≤ (Δ : ℝ) / n * A.card * B.card
      + lam * Δ * Real.sqrt ((A.card : ℝ) * B.card) := by
    have := (abs_le.mp hmixAB).2
    linarith
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hfirst : (Δ : ℝ) / n * A.card * B.card ≤ Δ * τ * A.card := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.cast_zero, div_zero, zero_mul]
      have := mul_nonneg (mul_nonneg hΔR.le hτ) hA0
      linarith
    · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : (Δ : ℝ) / n * B.card ≤ Δ * τ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hnR]
        nlinarith
      nlinarith
  -- `(α - τ)|A| ≤ λ √(|A||B|)`
  have hkey : (α - τ) * A.card ≤ lam * Real.sqrt ((A.card : ℝ) * B.card) := by
    have h1 : Δ * ((α - τ) * A.card) ≤ Δ * (lam * Real.sqrt ((A.card : ℝ) * B.card)) := by
      nlinarith
    exact le_of_mul_le_mul_left h1 hΔR
  rcases eq_or_lt_of_le hA0 with hAz | hApos
  · rw [← hAz]
    have : 0 ≤ (α - τ) ^ 2 := sq_nonneg _
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    positivity
  · have hpos : 0 < (α - τ) * A.card := mul_pos hατ hApos
    have hsq : ((α - τ) * A.card) ^ 2 ≤ (lam * Real.sqrt ((A.card : ℝ) * B.card)) ^ 2 :=
      pow_le_pow_left₀ hpos.le hkey 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hA0 hB0)] at hsq
    have hsq2 : (α - τ) ^ 2 * A.card ^ 2 ≤ lam ^ 2 * (A.card * (τ * n)) := by
      have : lam ^ 2 * ((A.card : ℝ) * B.card) ≤ lam ^ 2 * (A.card * (τ * n)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hV hA0
      nlinarith
    have hsq3 : (α - τ) ^ 2 * A.card ≤ lam ^ 2 * (τ * n) := by
      have h := hsq2
      have : (α - τ) ^ 2 * (A.card : ℝ) ^ 2 = ((α - τ) ^ 2 * A.card) * A.card := by ring
      rw [this, show lam ^ 2 * ((A.card : ℝ) * (τ * n)) = (lam ^ 2 * (τ * n)) * A.card by ring]
        at h
      exact le_of_mul_le_mul_right h hApos
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
