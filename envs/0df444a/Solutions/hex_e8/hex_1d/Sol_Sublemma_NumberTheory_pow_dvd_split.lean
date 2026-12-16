-- Prove2me | solution 1 for Sublemma.NumberTheory.pow_dvd_split
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:20:32.507919+00:00
-- url     : https://prove2.me/submissions/75dc7bf8-082f-433d-8dee-2f835e1ebba8

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Int.Basic
namespace Sublemma.NumberTheory
theorem _root_.solution {p e n : ℕ} (hp : p.Prime) (h : p ^ e ∣ n * (n + 1)) :
    p ^ e ∣ n ∨ p ^ e ∣ n + 1 := by
  by_cases hpn : p ∣ n
  · left
    have hc : Nat.Coprime (p^e) (n+1) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h1
      have h2 : p ∣ 1 := (Nat.dvd_add_right hpn).mp h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
    exact hc.dvd_of_dvd_mul_right h
  · right
    have hc : Nat.Coprime (p^e) n := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn)
    exact hc.dvd_of_dvd_mul_left h
end Sublemma.NumberTheory
