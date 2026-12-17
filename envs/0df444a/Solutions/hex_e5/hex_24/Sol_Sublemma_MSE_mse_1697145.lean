-- Prove2me | solution 1 for Sublemma.MSE.mse_1697145
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:07:50.758913+00:00
-- url     : https://prove2.me/submissions/ae1e5499-c282-4277-b07e-aba233715f37

import Mathlib
import Definitions.hex_aa.hex_db.Def_Sublemma_Rem_mse_1697145

set_option autoImplicit false

open Problem

open Problem

private def primes : Fin 7 → ℕ := ![3,5,7,13,19,37,73]

private theorem cover : ∀ n : Fin 36, ∃ i : Fin 7, primes i ∣ 78557 * 2^n.val + 1 := by
  unfold primes
  decide +kernel

private theorem period (i : Fin 7) : 2^36 ≡ 1 [MOD primes i] := by
  fin_cases i <;> decide +kernel

theorem solution : ∀ j : ℕ,
    Odd (coefficient j) ∧ ∀ n : ℕ, ¬ (coefficient j * 2^n + 1).Prime := by
  intro j
  constructor
  · unfold coefficient
    exact ⟨39278 + 70050435*j, by omega⟩
  · intro n h
    obtain ⟨i,hi⟩ := cover ⟨n%36,Nat.mod_lt _ (by decide)⟩
    have hpow : (2 : ℕ)^n ≡ 2^(n%36) [MOD primes i] := calc
      (2 : ℕ)^n = 2^(n%36 + 36*(n/36)) := congrArg (fun t : ℕ => (2 : ℕ)^t) (Nat.mod_add_div n 36).symm
      _ = 2^(n%36)*(2^36)^(n/36) := by rw [pow_add,pow_mul]
      _ ≡ 2^(n%36) [MOD primes i] := by
        simpa using ((period i).pow (n/36)).mul_left (2^(n%36))
    have hdiv : primes i ∣ 78557*2^n+1 :=
      Nat.modEq_zero_iff_dvd.mp (((hpow.mul_left 78557).add_right 1).trans
        (Nat.modEq_zero_iff_dvd.mpr hi))
    have hm : primes i ∣ 140100870 := by fin_cases i <;> decide +kernel
    have hmore : primes i ∣ (140100870*j)*2^n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm j) _
    have hk : primes i ∣ coefficient j*2^n+1 := by
      unfold coefficient
      rw [show (78557+140100870*j)*2^n+1 = (78557*2^n+1)+(140100870*j)*2^n by ring]
      exact dvd_add hdiv hmore
    have hmin : 2 ≤ primes i := by fin_cases i <;> decide
    have hmax : primes i ≤ 73 := by fin_cases i <;> decide
    have h1 : 1 ≤ 2^n := Nat.one_le_pow n 2 (by decide)
    have hsmall : 78557 ≤ coefficient j*2^n := by
      calc
        78557 ≤ coefficient j := by simp [coefficient]
        _ = coefficient j * 1 := by simp
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    rcases (Nat.dvd_prime h).1 hk with he | he <;> omega
