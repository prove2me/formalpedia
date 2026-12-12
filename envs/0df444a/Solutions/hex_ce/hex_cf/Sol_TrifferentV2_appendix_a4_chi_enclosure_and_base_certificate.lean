-- Prove2me | solution 1 for TrifferentV2.appendix_a4_chi_enclosure_and_base_certificate
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:35:20.163072+00:00
-- url     : https://prove2.me/submissions/ce295db9-df1c-4a80-9773-9e27f89d01e1

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution (u v : Int)
    (h1 : -v ≤ 3 * u) (h2 : 3 * u ≤ v) :
    9 * (v ^ 2 - u ^ 2) ≥ 8 * v ^ 2 ∧
    -- Exact kernel check for chi = 1/3 (u=1, v=3), q=2 tail majorant 1/540:
    -- 56/81 + 1/540 = 1123/1620, and L_4(1/3) = 53056/76545 satisfies 56/81 < L_4(1/3) < 1123/1620
    (56 * 20 + 3 = 1123 ∧ 81 * 20 = 1620 ∧ 540 * 3 = 1620 ∧
     56 * 76545 < 53056 * 81 ∧ 53056 * 1620 < 1123 * 76545 ∧
     (2 * 2 + 1) * (3 ^ 2 - 1 ^ 2) * artanhTailNum 1 3 2 2 <
       2 * oddProd 2 2 * 1 ^ (2 * 2 + 1) * 3 ^ (2 * 2)) := by
  have hsq : 9 * u ^ 2 ≤ v ^ 2 := by
    have hnonneg : (v - 3 * u) * (v + 3 * u) ≥ 0 :=
      Int.mul_nonneg (by omega) (by omega)
    grind
  refine ⟨by grind, by decide⟩
