-- Prove2me | solution 1 for SchurWeylQmc.qmc3_case_both_eq_l1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:08:24.29684+00:00
-- url     : https://prove2.me/submissions/ef6e6bf3-18d4-4aca-8e28-97e8280a3abf

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution
    (m2 n2 l1 l2 l3 : Int)
    (hm : l1 ≥ m2 ∧ m2 ≥ 0) (hn : l1 ≥ n2 ∧ n2 ≥ 0)
    (hl : l1 ≥ l2 ∧ l2 ≥ l3 ∧ l3 ≥ 0)
    (hsum : l1 + l2 + l3 = 2 * l1 + m2 + n2)
    (hab : l1 + m2 ≥ l1 + n2)
    (hweyl : l3 ≤ m2 + n2) :
    qmc3Gain2 l1 m2 0 l1 n2 0 l1 l2 l3 ≤ 2 * (l1 + m2) := by
  have hl3_eq : l3 = m2 + n2 := by omega
  have hl1_eq : l1 = l2 := by omega
  have hid : 2 * (l1 + m2) - qmc3Gain2 l1 m2 0 l1 n2 0 l1 l2 l3
      = 2 * n2 * (m2 - 1) := by
    unfold qmc3Gain2 c2_3
    rw [hl3_eq, hl1_eq]; grind
  by_cases hn2 : n2 = 0
  · have hz : 2 * n2 * (m2 - 1) = 0 := by rw [hn2]; grind
    omega
  · have hm2_ge1 : m2 ≥ 1 := by omega
    have hprod : 0 ≤ 2 * n2 * (m2 - 1) := Int.mul_nonneg (by omega) (by omega)
    omega
