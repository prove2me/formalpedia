-- Prove2me | solution 1 for GlobalTheory.OddFrame.levelOne_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:46:39.079751+00:00
-- url     : https://prove2.me/submissions/fce0c1f5-d7e7-4b38-9fbc-537bb831a391

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_63.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPointSlashEvaluationsIndependentGammaStatement
import Definitions.hex_78.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEisensteinSlashNeOutsideGammaStatement
import Definitions.hex_80.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOddWeightFrameDetNeZeroStatement
import Definitions.hex_6e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOddFrameNotReducesToSmallerOddWeightStatement
import Definitions.hex_8b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesOfDetEvMEqZeroStatement
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesToSmallerOddWeightOfLeadingCoeffMatrixDetStatement
import Definitions.hex_f4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTendstoSlashEvaluationMatrixMulStatement
import Definitions.hex_54.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualOddFrameCuspFormsStatement
import Definitions.hex_2e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSmulInvOfMulTendstoInvertibleMatrixStatement
import Definitions.hex_bb.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelOneTwelveMulFinrankModularFormLowerBoundStatement
import Definitions.hex_98.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalOfGammaLeStatement
import Definitions.hex_07.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlusMinusCosetRepresentativesTwoMulCardStatement
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumFinrankLevelOneLeFinrankOfFrameStatement
import Definitions.hex_f4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumFinrankLevelOneLeFinrankCuspFormOfFrameStatement
import Definitions.hex_33.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeMulCardOddFrameWeightsDvdThreeStatement
import Definitions.hex_6f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddWeightModularCuspDimensionLowerBound
import Theorems.hex_2e.hex_4e.Thm_GlobalTheory_T_levelOne_twelve_mul_finrank_modularForm_lower_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
theorem _root_.solution (k j : ℤ) (hk : Odd k) (hj : Odd j) :
    2 * k - 2 + 4 * (if k % 3 = 0 then 1 else if k % 3 = 2 then -1 else 0) * (3 * (if (3 : ℤ) ∣ j then 1 else 0) - 1)
      ≤ 12 * ((Module.finrank ℂ (ModularForm 𝒮ℒ (k - j)) : ℤ) +
        (Module.finrank ℂ (ModularForm 𝒮ℒ (k - (12 - j))) : ℤ)) := by
  have ha := GlobalTheory.T.levelOne_twelve_mul_finrank_modularForm_lower_bound (k - j) (hk.sub_odd hj)
  have hb := GlobalTheory.T.levelOne_twelve_mul_finrank_modularForm_lower_bound (k - (12 - j)) (hk.sub_odd (Even.sub_odd (by decide) hj))
  rw [Int.odd_iff] at hk hj
  generalize (Module.finrank ℂ (ModularForm 𝒮ℒ (k - j)) : ℤ) = a at *
  generalize (Module.finrank ℂ (ModularForm 𝒮ℒ (k - (12 - j))) : ℤ) = b at *
  have e4 : ((if (k - j) % 4 = 0 then 1 else -1) : ℤ) + (if (k - (12 - j)) % 4 = 0 then 1 else -1) = 0 := by
    split_ifs <;> omega
  have e3 : ((if (k - j) % 6 = 0 then 1 else if (k - j) % 6 = 2 then -1 else 0) : ℤ) +
      (if (k - (12 - j)) % 6 = 0 then 1 else if (k - (12 - j)) % 6 = 2 then -1 else 0) =
      (if k % 3 = 0 then 1 else if k % 3 = 2 then -1 else 0) * (3 * (if (3 : ℤ) ∣ j then 1 else 0) - 1) := by
    split_ifs <;> omega
  rw [mul_assoc, ← e3]
  linarith
end GlobalTheory.OddFrame
