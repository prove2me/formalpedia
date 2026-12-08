-- Prove2me | solution 1 for ImaginaryBiluLinial.thm3_odd_order_floor_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T18:29:20.083347+00:00
-- url     : https://prove2.me/submissions/d9ff5463-6a24-42f4-9f03-3cc77efefffb

import Definitions.hex_84.hex_ee.Def_ImaginaryBiluLinialCore_8HTT8B

open ImaginaryBiluLinial ImaginaryBiluLinial.ZGauss ImaginaryBiluLinial.SkewAlg

theorem solution (r q d M : Int)
    (hqr : q ≤ r) (hbound : (2 * r + 1) * d ≤ 2 * q * (M * M)) :
    (2 * r + 1) * d ≤ 2 * r * (M * M) := by
  have hM2 : 0 ≤ M * M := by
    have htri : M ≤ 0 ∨ 0 ≤ M := Int.le_total M 0
    rcases htri with hle | hge
    · have := Int.mul_nonneg (by omega : 0 ≤ -M) (by omega : 0 ≤ -M)
      rw [Int.neg_mul_neg] at this
      exact this
    · exact Int.mul_nonneg hge hge
  have hdiff : 0 ≤ (2 * r - 2 * q) * (M * M) := Int.mul_nonneg (by omega) hM2
  have hexp : 2 * r * (M * M) - 2 * q * (M * M) = (2 * r - 2 * q) * (M * M) :=
    (Int.sub_mul (2 * r) (2 * q) (M * M)).symm
  omega
