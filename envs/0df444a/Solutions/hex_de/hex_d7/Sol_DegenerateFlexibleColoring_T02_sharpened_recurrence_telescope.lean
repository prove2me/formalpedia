-- Prove2me | solution 1 for DegenerateFlexibleColoring.T02_sharpened_recurrence_telescope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:46:30.112104+00:00
-- url     : https://prove2.me/submissions/687fe410-832c-4839-b7f9-fb5787abda40

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (M ell : Nat) (hM : 1 ≤ M) :
    (M - 1) * powNat M ell + powNat M ell = powNat M (ell + 1) := by
  have hM1 : (M - 1) + 1 = M := by omega
  calc (M - 1) * powNat M ell + powNat M ell
      = (M - 1) * powNat M ell + 1 * powNat M ell := by rw [Nat.one_mul]
    _ = ((M - 1) + 1) * powNat M ell := (Nat.add_mul (M - 1) 1 (powNat M ell)).symm
    _ = M * powNat M ell := by rw [hM1]
    _ = powNat M (ell + 1) := rfl
