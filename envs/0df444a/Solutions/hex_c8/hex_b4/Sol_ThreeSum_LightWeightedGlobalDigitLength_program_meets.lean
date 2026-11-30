-- Prove2me | solution 1 for ThreeSum.LightWeightedGlobalDigitLength.program_meets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:54:27.712648+00:00
-- url     : https://prove2.me/submissions/1934c96b-c922-496c-bab9-10725e5f6b35

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_d5.hex_a5.Def_Submission_Weighted_Global_TernarySignedPadding
import Definitions.hex_18.hex_74.Def_Submission_ThreeSumApsp_Lang_Lib_Logs
import Definitions.hex_c3.hex_d8.Def_Submission_Weighted_Global_LightTernaryDigitLength
import Theorems.hex_02.hex_bb.Thm_ThreeSum_LightWeightedGlobalDigitLength_meets
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Theorems.hex_73.hex_14.Thm_ThreeSum_LightCacheEnumeration_meets
import Definitions.hex_a4.hex_0e.Def_WeightedCache3SUM_Alias_3252ff1ef14149f2
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_db.hex_4d.Def_WeightedCache3SUM_Alias_9a4576158068ee52
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_00.hex_2d.Thm_ThreeSum_LightTernaryDivide_meets
import Theorems.hex_46.hex_ea.Thm_ThreeSum_LightTernaryEnumeration_meets
import Theorems.hex_ac.hex_2a.Thm_ThreeSum_LightTernaryEulerMemo_meets
import Theorems.hex_87.hex_cd.Thm_ThreeSum_LightTernaryEulerRow_meets
import Theorems.hex_09.hex_6f.Thm_ThreeSum_LightTernaryEulerScan_meets
import Theorems.hex_71.hex_a4.Thm_ThreeSum_LightTernaryInversePass_meets
import Theorems.hex_44.hex_d4.Thm_ThreeSum_LightTernaryMetadata_meets
import Theorems.hex_42.hex_50.Thm_ThreeSum_LightTernaryPass_meets
import Theorems.hex_5a.hex_25.Thm_ThreeSum_LightTernaryProduct_meets
import Theorems.hex_ad.hex_e8.Thm_ThreeSum_LightTernaryQueryLookup_meets
import Theorems.hex_4d.hex_ff.Thm_ThreeSum_LightTernaryRankTable_meets
import Theorems.hex_bb.hex_4c.Thm_ThreeSum_LightTernaryRank_meets
import Theorems.hex_87.hex_36.Thm_ThreeSum_LightWeightedBankAssembly_meets
import Theorems.hex_21.hex_4f.Thm_ThreeSum_LightWeightedCost_meets
import Theorems.hex_cc.hex_b2.Thm_ThreeSum_LightWeightedEulerMetadata_meets
import Theorems.hex_2e.hex_0c.Thm_ThreeSum_LightWeightedNearDigits_meets
import Theorems.hex_66.hex_2d.Thm_ThreeSum_LightWeightedNearEnumerationMain_meets
import Theorems.hex_db.hex_34.Thm_ThreeSum_LightWeightedNearSourceWords_meets
import Theorems.hex_78.hex_bd.Thm_ThreeSum_LightWeightedNearSource_meets
import Theorems.hex_e2.hex_bf.Thm_ThreeSum_LightWeightedPredecessorTable_meets
import Theorems.hex_17.hex_be.Thm_ThreeSum_LightWeightedPredecessor_meets


set_option autoImplicit false
open ThreeSum ThreeSum.LightWeightedGlobalDigitLength
open Light WeightedGlobalSignedPadding
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightWeightedGlobalDigitLength
theorem _root_.solution {b U r : ℕ} (μ : ℕ→ℤ) (hb : 1<b) (hd : d<lim.depth)
    (hword : (word b (4*U+1)+r+4 : ℤ)≤lim.word) :
    Meets lim program 0 d [U,b,r] μ (time b U)
      (fun J ν => J=(paddedLength b U r : ℤ) ∧ ν=μ) :=
  meets rfl rfl μ hb hd hword
end ThreeSum.LightWeightedGlobalDigitLength
