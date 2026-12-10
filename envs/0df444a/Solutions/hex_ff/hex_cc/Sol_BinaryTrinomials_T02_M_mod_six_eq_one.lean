-- Prove2me | solution 1 for BinaryTrinomials.T02_M_mod_six_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:12:20.038792+00:00
-- url     : https://prove2.me/submissions/1abd5c0c-a3e7-4347-bf76-664da33e19b0

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_67.hex_71.Thm_BinaryTrinomials_pow4_mod3

open BinaryTrinomials

theorem solution (k : Nat) (hk : 1 ≤ k) : M_mod k % 6 = 1 := by
  cases k with
  | zero => omega
  | succ j =>
    unfold M_mod pow4
    have h := pow4_mod3 j
    omega
