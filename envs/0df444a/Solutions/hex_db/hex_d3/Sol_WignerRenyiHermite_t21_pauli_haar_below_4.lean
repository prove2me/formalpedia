-- Prove2me | solution 1 for WignerRenyiHermite.t21_pauli_haar_below_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:26:12.047595+00:00
-- url     : https://prove2.me/submissions/d804f760-98a7-4e5b-aab5-68ca6a4738a3

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (m : Nat) :
    let d : Int := (m : Int) + 8
    3 * d ^ 2 * (d ^ 2 - 9) + 24 < 4 * d ^ 2 * (d ^ 2 - 9) := by
  intro d
  have hd : d ≥ 8 := by simp only [d]; omega
  have h1 : d ^ 2 ≥ 64 := by nlinarith
  have h2 : d ^ 2 * (d ^ 2 - 9) ≥ 64 * 55 := by nlinarith
  nlinarith
