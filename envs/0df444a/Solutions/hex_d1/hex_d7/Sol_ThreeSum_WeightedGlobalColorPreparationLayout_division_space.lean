-- Prove2me | solution 1 for ThreeSum.WeightedGlobalColorPreparationLayout.division_space
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T14:10:24.664871+00:00
-- url     : https://prove2.me/submissions/22208c52-5ee4-47df-a1e0-aa7f2289dcf2

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_e0.hex_db.Def_Submission_Weighted_Global_LightTernaryColorPreparation
import Definitions.hex_ee.hex_0d.Def_Submission_Weighted_Global_TernaryColorPreparationLayout

set_option autoImplicit false
open ThreeSum ThreeSum.WeightedGlobalColorPreparationLayout
open LightWeightedGlobalColorPreparation
set_option maxHeartbeats 1000000
namespace ThreeSum.WeightedGlobalColorPreparationLayout
theorem _root_.solution (free n W nA nB nC J U : ℕ) :
    LightTernarySignedMatrix.space (work free n W nA nB nC J) U≤arenaFree free n W nA nB nC J U ∧
    LightTernaryCarryCodes.space (work free n W nA nB nC J) (2^J)≤arenaFree free n W nA nB nC J U := by
  have hu := Nat.log_le_self 2 (3*U+1)
  have hq := Nat.log_le_self 2 (2^J+1)
  constructor
  · unfold LightTernarySignedMatrix.space LightTernarySignedRow.space LightOutputDecodeDigits.space arenaFree
    apply Nat.add_le_add_left
    calc
      _ ≤ (3*U+1)+2 := Nat.add_le_add_right hu 2
      _ ≤ _ := by nlinarith [Nat.zero_le (2^J)]
  · unfold LightTernaryCarryCodes.space LightOutputDecodeDigits.space arenaFree
    apply Nat.add_le_add_left
    calc
      _ ≤ (2^J+1)+2 := Nat.add_le_add_right hq 2
      _ ≤ _ := by nlinarith [Nat.zero_le (2^J)]
end ThreeSum.WeightedGlobalColorPreparationLayout
