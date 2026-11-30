-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaSourceControlBudget.bank_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T16:15:26.920316+00:00
-- url     : https://prove2.me/submissions/f2b9bc22-4791-4c9a-8afe-e4ba57d2cfcf

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_9a.hex_13.Def_Submission_Weighted_Global_TernaryArenaSourceControls
import Definitions.hex_77.hex_55.Def_Submission_Weighted_Global_TernaryArenaSourceControlBudget
import Theorems.hex_e9.hex_0e.Thm_ThreeSum_TernaryAddresses_codes_strictly_sorted
import Theorems.hex_73.hex_be.Thm_ThreeSum_TernaryAddresses_mem_codes_lt
import Theorems.hex_4d.hex_f1.Thm_ThreeSum_TernaryNearEnumeration_codes_strictly_sorted
import Theorems.hex_4d.hex_02.Thm_ThreeSum_TernaryNearEnumeration_mem_codes_lt
import Theorems.hex_af.hex_17.Thm_ThreeSum_WeightedAddresses_codes_strictly_sorted
import Theorems.hex_11.hex_f4.Thm_ThreeSum_WeightedAddresses_mem_codes_lt
import Theorems.hex_26.hex_c5.Thm_ThreeSum_WeightedNearEnumeration_codes_strictly_sorted
import Theorems.hex_40.hex_e2.Thm_ThreeSum_WeightedNearEnumeration_mem_codes_lt


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaSourceControlBudget
open Light WeightedGlobalArenaSourceSetup WeightedGlobalArenaSourceControls
open WeightedGlobalArenaPairMass WeightedGlobalLocalParameters WeightedGlobalNativeCompleteFrontend
open WeightedGlobalCoverGoodMaps StageBounds
variable {p m F r : ℕ} [Fact p.Prime]
namespace ThreeSum.WeightedGlobalArenaSourceControlBudget
theorem _root_.solution (m r : ℕ) : nb m r≤4^(N m r) := by
  classical
  have hn : (bankCodes m r).Nodup := (WeightedAddresses.codes_strictly_sorted _ _).nodup
  calc
    _=((bankCodes m r).toFinset).card := (List.toFinset_card_of_nodup hn).symm
    _≤(Finset.range (4^(N m r))).card := by
      apply Finset.card_le_card
      intro a ha
      exact Finset.mem_range.mpr (WeightedAddresses.mem_codes_lt (List.mem_toFinset.mp ha))
    _=_ := Finset.card_range _
end ThreeSum.WeightedGlobalArenaSourceControlBudget
