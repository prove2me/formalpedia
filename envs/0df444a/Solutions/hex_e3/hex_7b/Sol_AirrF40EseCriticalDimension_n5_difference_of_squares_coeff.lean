-- Prove2me | solution 1 for AirrF40EseCriticalDimension.n5_difference_of_squares_coeff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:47:14.322288+00:00
-- url     : https://prove2.me/submissions/25267115-65c1-434f-8428-1dde4b943814

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem solution (mu1 mu2 : Nat) (hlt : mu1 < mu2) :
    (mu2 * mu2 - mu1 * mu1) + mu1 * mu1 = mu2 * mu2 ∧ mu2 * mu2 > mu1 * mu1 := by
  have hsq : mu1 * mu1 < mu2 * mu2 := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  exact ⟨by omega, hsq⟩
