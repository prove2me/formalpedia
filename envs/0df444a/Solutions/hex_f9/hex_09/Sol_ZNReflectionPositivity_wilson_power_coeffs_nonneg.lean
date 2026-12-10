-- Prove2me | solution 1 for ZNReflectionPositivity.wilson_power_coeffs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:23:45.331674+00:00
-- url     : https://prove2.me/submissions/81e95fbf-3711-414d-9b68-dfcca78f277b

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution (N d : Nat) (m : Fin N) :
    0 ≤ wilsonPowerCoeffs N d m := by
  induction d generalizing m with
  | zero =>
    simp only [wilsonPowerCoeffs]
    split <;> omega
  | succ k ih =>
    simp only [wilsonPowerCoeffs, stepWilson]
    have hpos : 0 < N := Nat.pos_of_ne_zero (by intro h; exact Fin.elim0 (h ▸ m))
    have h1 := ih ⟨(m.val + N - 1) % N, Nat.mod_lt _ hpos⟩
    have h2 := ih ⟨(m.val + 1) % N, Nat.mod_lt _ hpos⟩
    omega
