-- Prove2me | solution 1 for FrontierF133.pellLucasH_cassini_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:29:31.394616+00:00
-- url     : https://prove2.me/submissions/56b857b9-14e0-4855-b76b-c9dad5b0ed74

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ
import Theorems.hex_0b.hex_ba.Thm_FrontierF133_pell_step

open FrontierF133

theorem solution (k : Nat) :
    (pellLucasH (k + 1) * pellLucasH (k + 1) - 2 * pellLucasH (k + 1) * pellLucasH k - pellLucasH k * pellLucasH k) *
      (pellLucasH (k + 1) * pellLucasH (k + 1) - 2 * pellLucasH (k + 1) * pellLucasH k - pellLucasH k * pellLucasH k) = 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hrec : pellLucasH (k + 2) = 2 * pellLucasH (k + 1) + pellLucasH k := rfl
    rw [hrec, pell_step (pellLucasH k) (pellLucasH (k + 1)), Int.neg_mul_neg]
    exact ih
