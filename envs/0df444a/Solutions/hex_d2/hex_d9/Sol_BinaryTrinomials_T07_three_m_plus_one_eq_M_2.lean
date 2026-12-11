-- Prove2me | solution 2 for BinaryTrinomials.T07_three_m_plus_one_eq_M
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:10:04.3092+00:00
-- url     : https://prove2.me/submissions/b7b47fa6-a86e-4d40-9634-c96ee339fae7

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_46.hex_3f.Thm_BinaryTrinomials_T01_degree_divisibility_exact

open BinaryTrinomials

theorem solution (k : Nat) : 3 * m_deg k + 1 = M_mod k := by
  unfold M_mod
  have h := T01_degree_divisibility_exact k
  omega
