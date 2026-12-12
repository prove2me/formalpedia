-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.nat_succ_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:57:44.338011+00:00
-- url     : https://prove2.me/submissions/8eb863b6-c37e-4738-9f1e-35df027d0429

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (n p : Nat) (hp : 0 < p) :
    (n + 1) / p = n / p + if p ∣ (n + 1) then 1 else 0 := by
  have h1 := Nat.div_add_mod n p
  have h2 := Nat.div_add_mod (n + 1) p
  have hr1 : n % p < p := Nat.mod_lt n hp
  have hr2 : (n + 1) % p < p := Nat.mod_lt (n + 1) hp
  by_cases hdvd : p ∣ (n + 1)
  · simp only [hdvd, ↓reduceIte]
    have hmod0 : (n + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hmod0, Nat.add_zero] at h2
    have hdiv_ge : n / p < (n + 1) / p := by
      by_cases hlt : n / p < (n + 1) / p
      · exact hlt
      · have : p * ((n + 1) / p) ≤ p * (n / p) := Nat.mul_le_mul_left p (by omega)
        omega
    have hdiv_le : (n + 1) / p ≤ n / p + 1 := by
      by_cases hle : (n + 1) / p ≤ n / p + 1
      · exact hle
      · have : p * (n / p + 2) ≤ p * ((n + 1) / p) := Nat.mul_le_mul_left p (by omega)
        rw [Nat.mul_add] at this
        omega
    omega
  · simp only [hdvd, ↓reduceIte, Nat.add_zero]
    have hmod_ne : (n + 1) % p ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hge : n / p ≤ (n + 1) / p := Nat.div_le_div_right (Nat.le_succ n)
    have hle : (n + 1) / p ≤ n / p := by
      by_cases hle' : (n + 1) / p ≤ n / p
      · exact hle'
      · have : p * (n / p + 1) ≤ p * ((n + 1) / p) := Nat.mul_le_mul_left p (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
    omega
