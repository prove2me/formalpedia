-- Prove2me | solution 1 for NonPerronKyFan.sqrt5_irrational_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:36:33.542309+00:00
-- url     : https://prove2.me/submissions/b40579f2-5dd0-4581-b5ac-2eea0d26f95e

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4
import Theorems.hex_53.hex_64.Thm_NonPerronKyFan_sqrt5_irrational_nat

open NonPerronKyFan

theorem solution (a b : Int) (h : a * a = 5 * (b * b)) : a = 0 ∧ b = 0 := by
  have hnat : a.natAbs * a.natAbs = 5 * (b.natAbs * b.natAbs) := by
    have hcast : ((a.natAbs * a.natAbs : Nat) : Int) = ((5 * (b.natAbs * b.natAbs) : Nat) : Int) := by
      rw [Int.natCast_mul 5 (b.natAbs * b.natAbs), Int.natAbs_mul_self, Int.natAbs_mul_self]
      exact h
    exact Int.ofNat.inj hcast
  have ⟨h1, h2⟩ := sqrt5_irrational_nat a.natAbs b.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2⟩
