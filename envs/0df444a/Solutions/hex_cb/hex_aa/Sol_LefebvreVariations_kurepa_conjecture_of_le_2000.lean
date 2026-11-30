-- Prove2me | solution 1 for LefebvreVariations.kurepa_conjecture_of_le_2000
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T14:26:28.118988+00:00
-- url     : https://prove2.me/submissions/2fa44840-bdcc-43f1-8788-afd704f6ca91

import Mathlib

/-- trial division by `2 ≤ d ≤ 44` with `d < n`; complete for primes -/
def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && (List.range' 2 43).all (fun d => n ≤ d || n % d != 0)

lemma isPrimeB_complete (n : ℕ) (h : n.Prime) : isPrimeB n = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨h.two_le, fun d hd => ?_⟩
  by_cases hnd : n ≤ d
  · left; exact hnd
  · right; intro hmod
    exact (Nat.prime_def_lt'.mp h).2 d hd.1 (by omega) (Nat.dvd_of_mod_eq_zero hmod)

/-- `(∑_{j<k} j! mod p, k! mod p)` -/
def kfold (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1 % p)
  | k + 1 => match kfold p k with
    | (s, f) => ((s + f) % p, f * (k + 1) % p)

lemma kfold_eq (p : ℕ) : ∀ k, kfold p k = ((∑ j ∈ Finset.range k, j.factorial) % p, k.factorial % p) := by
  intro k
  induction k with
  | zero => simp [kfold]
  | succ k ih =>
    rw [kfold, ih]
    simp only [Finset.sum_range_succ, Nat.factorial_succ, Prod.mk.injEq]
    constructor
    · simp [Nat.add_mod]
    · rw [mul_comm (k + 1), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

lemma kcheck0 : (List.range' 0 700).all (fun p => !isPrimeB p || p == 2 || (kfold p p).1 != 0) = true := by
  decide +kernel

lemma kcheck700 : (List.range' 700 600).all (fun p => !isPrimeB p || p == 2 || (kfold p p).1 != 0) = true := by
  decide +kernel

lemma kcheck1300 : (List.range' 1300 400).all (fun p => !isPrimeB p || p == 2 || (kfold p p).1 != 0) = true := by
  decide +kernel

lemma kcheck1700 : (List.range' 1700 301).all (fun p => !isPrimeB p || p == 2 || (kfold p p).1 != 0) = true := by
  decide +kernel

theorem solution (p : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hle : p ≤ 2000) :
    ¬ (p : ℤ) ∣ ∑ j ∈ Finset.range p, (Nat.factorial j : ℤ) := by
  have hc : (!isPrimeB p || p == 2 || (kfold p p).1 != 0) = true := by
    rcases (show p < 700 ∨ (700 ≤ p ∧ p < 1300) ∨ (1300 ≤ p ∧ p < 1700) ∨ 1700 ≤ p by omega)
      with h | h | h | h
    · exact List.all_eq_true.mp kcheck0 p (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact List.all_eq_true.mp kcheck700 p (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact List.all_eq_true.mp kcheck1300 p (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact List.all_eq_true.mp kcheck1700 p (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp [isPrimeB_complete p hp, hp_odd, kfold_eq] at hc
  rw [← Nat.cast_sum, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
  exact hc
