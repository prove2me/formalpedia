-- Prove2me | solution 1 for BlumeMayle2026.example_7337_320
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T22:42:41.298088+00:00
-- url     : https://prove2.me/submissions/2f33b5a5-df05-4af9-ba35-305624d2ba04

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs

open BlumeMayle2026

theorem solution : Jump 7337 320 := by
  have hs : ∀ p : ℕ, p.Prime → ArithmeticFunction.sigma 1 p = p + 1 := by
    intro p hp
    have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := p) (i := 1) hp
    rw [pow_one] at h
    rw [h]
    simp [Finset.sum_range_succ]
    omega
  have hphi1 : Nat.totient 7337 = 6160 := by
    have e : (7337 : ℕ) = 11 * 23 * 29 := by norm_num
    rw [e, Nat.totient_mul (by decide : Nat.Coprime (11 * 23) 29),
      Nat.totient_mul (by decide : Nat.Coprime 11 23),
      Nat.totient_prime (by norm_num : Nat.Prime 11),
      Nat.totient_prime (by norm_num : Nat.Prime 23),
      Nat.totient_prime (by norm_num : Nat.Prime 29)]
  have hphi2 : Nat.totient 7657 = 6480 := by
    have e : (7657 : ℕ) = 13 * 19 * 31 := by norm_num
    rw [e, Nat.totient_mul (by decide : Nat.Coprime (13 * 19) 31),
      Nat.totient_mul (by decide : Nat.Coprime 13 19),
      Nat.totient_prime (by norm_num : Nat.Prime 13),
      Nat.totient_prime (by norm_num : Nat.Prime 19),
      Nat.totient_prime (by norm_num : Nat.Prime 31)]
  have hsig1 : ArithmeticFunction.sigma 1 7337 = 8640 := by
    have e : (7337 : ℕ) = 11 * 23 * 29 := by norm_num
    rw [e, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (11 * 23) 29),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime 11 23),
      hs 11 (by norm_num), hs 23 (by norm_num), hs 29 (by norm_num)]
    norm_num
  have hsig2 : ArithmeticFunction.sigma 1 7657 = 8960 := by
    have e : (7657 : ℕ) = 13 * 19 * 31 := by norm_num
    rw [e, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (13 * 19) 31),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime 13 19),
      hs 13 (by norm_num), hs 19 (by norm_num), hs 31 (by norm_num)]
    norm_num
  unfold Jump
  rw [show 7337 + 320 = 7657 from rfl, hphi2, hphi1, hsig2, hsig1]
  norm_num
