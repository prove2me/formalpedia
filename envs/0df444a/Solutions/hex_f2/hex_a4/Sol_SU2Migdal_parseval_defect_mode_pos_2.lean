-- Prove2me | solution 2 for SU2Migdal.parseval_defect_mode_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:18:18.987023+00:00
-- url     : https://prove2.me/submissions/25ce21bf-cc2a-40e7-910d-d1ede0cac18d

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (n : Nat) (hn : 1 ≤ n) :
    ((n : Int) + 1) * ((n : Int) + 1) - 1 = casimir4 n ∧ casimir4 n ≥ 3 := by
  simp only [casimir4]
  constructor
  · grind
  · have hm : (n : Int) = ((n - 1 : Nat) : Int) + 1 := by omega
    have hnn : (0 : Int) ≤ ((n - 1 : Nat) : Int) := by omega
    have hsq : (0 : Int) ≤ ((n - 1 : Nat) : Int) * ((n - 1 : Nat) : Int) :=
      Int.mul_nonneg hnn hnn
    have hexp : (n : Int) * ((n : Int) + 2) =
        ((n - 1 : Nat) : Int) * ((n - 1 : Nat) : Int) + 4 * ((n - 1 : Nat) : Int) + 3 := by
      rw [hm]; grind
    omega
