-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.unclean_primes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:01:56.730075+00:00
-- url     : https://prove2.me/submissions/f76ea913-4586-4c83-ba46-62c55739ce50

import Mathlib
set_option autoImplicit false
theorem solution (Cs : Finset ℤ) (c : ℤ) (D : ℝ) (hD1 : 1 ≤ D) (Pr : Finset ℕ) (P : ℕ)
    (hP : 2 ≤ P) (hPr : ∀ q ∈ Pr, q.Prime ∧ P ≤ q)
    (hD : ∀ c' ∈ Cs, ((c' - c).natAbs : ℝ) ≤ D) :
    ((Pr.filter (fun q : ℕ => ∃ c' ∈ Cs, c' ≠ c ∧ (q : ℤ) ∣ c' - c)).card : ℝ) ≤
      Cs.card * (Real.log D / Real.log P) := by
  have hPr1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have hlogP : 0 < Real.log P := Real.log_pos hPr1
  have one : ∀ c' ∈ Cs, ((Pr.filter (fun q : ℕ => c' ≠ c ∧ (q : ℤ) ∣ c' - c)).card : ℝ) ≤
      Real.log D / Real.log P := by
    intro c' hc'
    by_cases hcc : c' = c
    · have : Pr.filter (fun q : ℕ => c' ≠ c ∧ (q : ℤ) ∣ c' - c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro q _ h; exact h.1 hcc
      rw [this, Finset.card_empty, Nat.cast_zero]
      exact div_nonneg (Real.log_nonneg hD1) hlogP.le
    · set S := Pr.filter (fun q : ℕ => c' ≠ c ∧ (q : ℤ) ∣ c' - c)
      have hd : c' - c ≠ 0 := sub_ne_zero.mpr hcc
      have hdiv : (∏ q ∈ S, q) ∣ (c' - c).natAbs := by
        apply Finset.prod_primes_dvd
        · intro a ha; rw [Finset.mem_filter] at ha; exact (hPr a ha.1).1.prime
        · intro a ha; rw [Finset.mem_filter] at ha; exact Int.natCast_dvd.mp ha.2.2
      have hpos : 0 < (c' - c).natAbs := Int.natAbs_pos.mpr hd
      have hpow : P ^ S.card ≤ (c' - c).natAbs :=
        (Finset.pow_card_le_prod S id P (fun q hq => by
          rw [Finset.mem_filter] at hq; exact (hPr q hq.1).2)).trans (Nat.le_of_dvd hpos hdiv)
      rw [le_div_iff₀ hlogP, ← Real.log_pow]
      apply Real.log_le_log (by positivity)
      calc ((P : ℝ) ^ S.card) ≤ ((c' - c).natAbs : ℝ) := by exact_mod_cast hpow
        _ ≤ D := hD c' hc'
  have hsub : Pr.filter (fun q : ℕ => ∃ c' ∈ Cs, c' ≠ c ∧ (q : ℤ) ∣ c' - c) ⊆
      Cs.biUnion (fun c' => Pr.filter (fun q : ℕ => c' ≠ c ∧ (q : ℤ) ∣ c' - c)) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨c', hc', h⟩ := hq.2
    rw [Finset.mem_biUnion]
    exact ⟨c', hc', Finset.mem_filter.mpr ⟨hq.1, h⟩⟩
  calc ((Pr.filter (fun q : ℕ => ∃ c' ∈ Cs, c' ≠ c ∧ (q : ℤ) ∣ c' - c)).card : ℝ)
      ≤ ((Cs.biUnion (fun c' => Pr.filter (fun q : ℕ => c' ≠ c ∧ (q : ℤ) ∣ c' - c))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ c' ∈ Cs, ((Pr.filter (fun q : ℕ => c' ≠ c ∧ (q : ℤ) ∣ c' - c)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _c' ∈ Cs, Real.log D / Real.log P := Finset.sum_le_sum one
    _ = Cs.card * (Real.log D / Real.log P) := by rw [Finset.sum_const, nsmul_eq_mul]
