-- Prove2me | solution 2 for IsingPottsLadderV4.os_multitime_gns_nullspace_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:45:05.481016+00:00
-- url     : https://prove2.me/submissions/f355dce0-7fd9-4c31-981c-30dcee2d7ebf

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
import Theorems.hex_94.hex_03.Thm_IsingPottsLadderV4_os_multitime_factorization_and_positivity
import Theorems.hex_f3.hex_83.Thm_IsingPottsLadderV4_sq_eq_zero_iff
import Theorems.hex_b7.hex_00.Thm_IsingPottsLadderV4_sq_nonneg

open IsingPottsLadderV4

theorem solution (Wplus F : Bool → Nat → Int) (M : Nat) :
    osPairing Wplus F F M = 0 ↔
    (osBoundaryProj Wplus F M false = 0 ∧ osBoundaryProj Wplus F M true = 0) := by
  have ⟨hfac, _⟩ := os_multitime_factorization_and_positivity Wplus F F M
  rw [hfac]
  constructor
  · intro h0
    have hsq0 := sq_nonneg (osBoundaryProj Wplus F M false)
    have hsq1 := sq_nonneg (osBoundaryProj Wplus F M true)
    have ha : osBoundaryProj Wplus F M false * osBoundaryProj Wplus F M false = 0 := by omega
    have hb : osBoundaryProj Wplus F M true * osBoundaryProj Wplus F M true = 0 := by omega
    exact ⟨(sq_eq_zero_iff _).mp ha, (sq_eq_zero_iff _).mp hb⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; simp
