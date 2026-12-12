-- Prove2me | solution 2 for WignerRenyiHermite.t21_pauli_haar_below_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:29:26.360819+00:00
-- url     : https://prove2.me/submissions/dba5fd75-c141-41b3-9b57-164bb7f9fb4e

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_ee.hex_12.Thm_WignerRenyiHermite_poly_close

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (m : Nat) :
    let d : Int := (m : Int) + 8
    3 * d ^ 2 * (d ^ 2 - 9) + 24 < 4 * d ^ 2 * (d ^ 2 - 9) := by
  intro d
  have hm : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  have hd : 8 ≤ d := by dsimp only [d]; omega
  have h1 : 64 ≤ d * d := Int.mul_le_mul hd hd (by decide) (by omega)
  have hsq : d ^ 2 = d * d := by
    apply poly_close d 0 0 0 (.pow (.var 0) 2) (.mul (.var 0) (.var 0)) <;> rfl
  rw [hsq]
  have h2 : 55 ≤ d * d - 9 := by omega
  have h3 : 64 * 55 ≤ (d * d) * (d * d - 9) := Int.mul_le_mul h1 h2 (by decide) (by omega)
  have hmul : 4 * (d * d) * (d * d - 9) - 3 * (d * d) * (d * d - 9) = (d * d) * (d * d - 9) := by
    apply poly_close (d * d) (d * d - 9) 0 0
      (.sub (.mul (.mul (.const 4) (.var 0)) (.var 1)) (.mul (.mul (.const 3) (.var 0)) (.var 1)))
      (.mul (.var 0) (.var 1)) <;> rfl
  omega
