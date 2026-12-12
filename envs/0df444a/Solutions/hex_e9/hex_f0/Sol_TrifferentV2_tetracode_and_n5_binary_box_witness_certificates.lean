-- Prove2me | solution 1 for TrifferentV2.tetracode_and_n5_binary_box_witness_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:35:53.683317+00:00
-- url     : https://prove2.me/submissions/6a37db35-4a7b-416a-8fee-0d1613c50810

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_41.hex_2b.Thm_TrifferentV2_binary_box_exact_incidence_identities

open TrifferentV2 TrifferentV2.F9

theorem solution :
    IsTrifferentCode 5 triffCode5 ∧
    triffCode5.length = 10 ∧
    (countZeroBoxes 1 triffCode1, countSingleBoxes 1 triffCode1, countDoubleBoxes 1 triffCode1) = (0, 0, 3) ∧
    (countZeroBoxes 2 triffCode2, countSingleBoxes 2 triffCode2, countDoubleBoxes 2 triffCode2) = (1, 0, 8) ∧
    (countZeroBoxes 3 triffCode3, countSingleBoxes 3 triffCode3, countDoubleBoxes 3 triffCode3) = (3, 0, 24) ∧
    (countZeroBoxes 4 tetracode, countSingleBoxes 4 tetracode, countDoubleBoxes 4 tetracode) = (9, 0, 72) ∧
    (countZeroBoxes 5 triffCode5 + countSingleBoxes 5 triffCode5 + countDoubleBoxes 5 triffCode5 = 243 ∧
     countSingleBoxes 5 triffCode5 + 2 * countDoubleBoxes 5 triffCode5 = 320) := by
  have h5 : IsTrifferentCode 5 triffCode5 := by
    refine ⟨by decide, by decide, ?_⟩
    intro x hx y hy z hz h1 h2 h3
    revert x y z hx hy hz h1 h2 h3
    decide
  have hbox5 := binary_box_exact_incidence_identities 5 triffCode5 h5
  refine ⟨h5, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simpa [triffCode5] using hbox5
