-- Prove2me | solution 1 for BesselWronskianParity.envelope_polynomial_domination
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:02:04.111211+00:00
-- url     : https://prove2.me/submissions/54efc853-c2d1-42a7-a3e4-1a9004d2d5b1

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution (m : Nat) :
    m * (m + 1) * (2 * m + 1) ≤ 6 * (m + 1) * (m + 1) * (m + 1) := by
  have h1 : m ≤ m + 1 := by omega
  have h2 : 2 * m + 1 ≤ 6 * (m + 1) := by omega
  have h3 : m * (2 * m + 1) ≤ (m + 1) * (6 * (m + 1)) := Nat.mul_le_mul h1 h2
  have h4 : m * (2 * m + 1) * (m + 1) ≤ (m + 1) * (6 * (m + 1)) * (m + 1) :=
    Nat.mul_le_mul_right (m + 1) h3
  have hl : m * (m + 1) * (2 * m + 1) = m * (2 * m + 1) * (m + 1) := by grind
  have hr : (m + 1) * (6 * (m + 1)) * (m + 1) = 6 * (m + 1) * (m + 1) * (m + 1) := by grind
  omega
