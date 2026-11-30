-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.case3_primes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:30:48.140048+00:00
-- url     : https://prove2.me/submissions/5b1da93d-7c3d-4970-a93d-b2fb7b2648bb

import Mathlib
set_option autoImplicit false
theorem solution (B : Finset ℤ) (D : ℝ) (hD1 : 1 ≤ D)
    (hD : ∀ b ∈ B, ∀ b' ∈ B, ((b - b').natAbs : ℝ) ≤ D) (Pr : Finset ℕ) (P : ℕ) (hP : 2 ≤ P)
    (hPr : ∀ q ∈ Pr, q.Prime ∧ P ≤ q) :
    (∑ q ∈ Pr, (((B ×ˢ B).filter (fun x => x.1 ≠ x.2 ∧ (q : ℤ) ∣ x.1 - x.2)).card : ℝ)) ≤
      (B.card : ℝ) ^ 2 * (Real.log D / Real.log P) := by
  have hPr1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have hlogP : 0 < Real.log P := Real.log_pos hPr1
  have one : ∀ x ∈ B ×ˢ B, ((Pr.filter (fun q : ℕ => x.1 ≠ x.2 ∧ (q : ℤ) ∣ x.1 - x.2)).card : ℝ) ≤
      Real.log D / Real.log P := by
    intro x hx
    rw [Finset.mem_product] at hx
    by_cases hcc : x.1 = x.2
    · have : Pr.filter (fun q : ℕ => x.1 ≠ x.2 ∧ (q : ℤ) ∣ x.1 - x.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro q _ h; exact h.1 hcc
      rw [this, Finset.card_empty, Nat.cast_zero]
      exact div_nonneg (Real.log_nonneg hD1) hlogP.le
    · set S := Pr.filter (fun q : ℕ => x.1 ≠ x.2 ∧ (q : ℤ) ∣ x.1 - x.2)
      have hd : x.1 - x.2 ≠ 0 := sub_ne_zero.mpr hcc
      have hdiv : (∏ q ∈ S, q) ∣ (x.1 - x.2).natAbs := by
        apply Finset.prod_primes_dvd
        · intro a ha; rw [Finset.mem_filter] at ha; exact (hPr a ha.1).1.prime
        · intro a ha; rw [Finset.mem_filter] at ha; exact Int.natCast_dvd.mp ha.2.2
      have hpos : 0 < (x.1 - x.2).natAbs := Int.natAbs_pos.mpr hd
      have hpow : P ^ S.card ≤ (x.1 - x.2).natAbs :=
        (Finset.pow_card_le_prod S id P (fun q hq => by
          rw [Finset.mem_filter] at hq; exact (hPr q hq.1).2)).trans (Nat.le_of_dvd hpos hdiv)
      rw [le_div_iff₀ hlogP, ← Real.log_pow]
      apply Real.log_le_log (by positivity)
      calc ((P : ℝ) ^ S.card) ≤ ((x.1 - x.2).natAbs : ℝ) := by exact_mod_cast hpow
        _ ≤ D := hD x.1 hx.1 x.2 hx.2
  have hswap : (∑ q ∈ Pr, (((B ×ˢ B).filter (fun x => x.1 ≠ x.2 ∧ (q : ℤ) ∣ x.1 - x.2)).card : ℝ)) =
      ∑ x ∈ B ×ˢ B, ((Pr.filter (fun q : ℕ => x.1 ≠ x.2 ∧ (q : ℤ) ∣ x.1 - x.2)).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  calc ∑ x ∈ B ×ˢ B, ((Pr.filter (fun q : ℕ => x.1 ≠ x.2 ∧ (q : ℤ) ∣ x.1 - x.2)).card : ℝ)
      ≤ ∑ _x ∈ B ×ˢ B, Real.log D / Real.log P := Finset.sum_le_sum one
    _ = (B.card : ℝ) ^ 2 * (Real.log D / Real.log P) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product]; push_cast; ring
