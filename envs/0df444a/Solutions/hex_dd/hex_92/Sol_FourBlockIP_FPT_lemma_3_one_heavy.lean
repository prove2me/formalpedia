-- Prove2me | solution 1 for FourBlockIP.FPT.lemma_3_one_heavy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:11:29.890981+00:00
-- url     : https://prove2.me/submissions/494fd602-eb50-40a7-812a-176f8d3899b9

import Mathlib

theorem solution {ℓ n : ℕ} (k d : ℕ) (hd : 2 * d ≤ k) (hℓ : ℓ ≤ d + 1)
    (v : Fin ℓ → Fin n → ℝ) (lam : Fin ℓ → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hsum : ∑ i, lam i = k) (istar : Fin ℓ) (hsmall : ∀ i, i ≠ istar → lam i < 1) :
    (k : ℝ) - ((ℓ : ℝ) - 1) ≤ lam istar ∧
    ∃ μ : Fin ℓ → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = k ∧
      ∑ i, μ i • v i = (2 : ℝ) • ∑ i, lam i • v i - (k : ℝ) • v istar := by
  classical
  have hrest : ∑ i ∈ Finset.univ.erase istar, lam i ≤ (ℓ : ℝ) - 1 := by
    calc ∑ i ∈ Finset.univ.erase istar, lam i ≤ ∑ i ∈ Finset.univ.erase istar, (1 : ℝ) :=
          Finset.sum_le_sum (fun i hi => (hsmall i (Finset.ne_of_mem_erase hi)).le)
      _ = (ℓ : ℝ) - 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
          simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact istar.elim0)
          push_cast [Nat.cast_sub this]; ring
  have hsplit : lam istar + ∑ i ∈ Finset.univ.erase istar, lam i = k := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ _), hsum]
  have hbig : (k : ℝ) - ((ℓ : ℝ) - 1) ≤ lam istar := by linarith
  refine ⟨hbig, fun i => 2 * lam i - if i = istar then (k : ℝ) else 0, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = istar
    · subst h; simp
      have hℓr : (ℓ : ℝ) ≤ d + 1 := by exact_mod_cast hℓ
      have hdr : 2 * (d : ℝ) ≤ k := by exact_mod_cast hd
      linarith
    · simp [h]; linarith [hlam i]
  · simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]; ring
  · simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ite_smul, zero_smul]
    simp
