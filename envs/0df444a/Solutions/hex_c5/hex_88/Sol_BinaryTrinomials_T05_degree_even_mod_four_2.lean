-- Prove2me | solution 2 for BinaryTrinomials.T05_degree_even_mod_four
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:09:31.018065+00:00
-- url     : https://prove2.me/submissions/63b8dd9a-fac2-4ab6-9dd2-ff698dfc3399

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_46.hex_3f.Thm_BinaryTrinomials_T01_degree_divisibility_exact

open BinaryTrinomials

theorem solution (k : Nat) (hk : 1 ≤ k) : m_deg k % 4 = 2 := by
  cases k with
  | zero => omega
  | succ j =>
    have hdiv := T01_degree_divisibility_exact (j + 1)
    have h4 : pow4 (j + 1) = 4 * pow4 j := rfl
    omega
