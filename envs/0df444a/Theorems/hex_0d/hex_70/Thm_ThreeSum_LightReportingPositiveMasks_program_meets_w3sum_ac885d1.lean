-- Prove2me | Theorems.hex_0d.hex_70.Thm_ThreeSum_LightReportingPositiveMasks_program_meets_w3sum_ac885d1
-- name    : ThreeSum.LightReportingPositiveMasks.program_meets_w3sum_ac885d1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T17:30:42.445124+00:00
-- url     : https://prove2.me/theorems/0d707172-366b-449e-ae27-21025cae2c4d
-- title:
--   Light Reporting Positive Masks: program meets
-- statement:
--   The Light Reporting Positive Masks construction uses the program meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightReportingPositiveMasks.lean#L37-L102
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightReportingPositiveMasks.lean#L37-L102

import Definitions.hex_32.hex_d7.Def_Submission_ThreeSum_LightReportingGatherPair
import Definitions.hex_06.hex_c0.Def_Submission_ThreeSum_ReportingHostPositive
import Definitions.hex_e1.hex_80.Def_Submission_ThreeSum_LightReportingPositiveMasks
import Theorems.hex_49.hex_5f.Thm_Light_Ends_next
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightBandLookup_program_meets
import Theorems.hex_4f.hex_10.Thm_ThreeSum_LightBlockBoxes_program_meets
import Definitions.hex_4e.hex_b6.Def_WeightedCache3SUM_Alias_427f455cbe093cd3
import Theorems.hex_01.hex_63.Thm_ThreeSum_LightBlockChildren_program_meets
import Theorems.hex_d8.hex_d3.Thm_ThreeSum_LightBlockQuery_program_meets
import Theorems.hex_e5.hex_c9.Thm_ThreeSum_LightBoxStages_program_meets
import Theorems.hex_40.hex_c0.Thm_ThreeSum_LightBoxSum_program_meets
import Theorems.hex_5f.hex_2c.Thm_ThreeSum_LightCanonicalBoxSum_program_meets
import Theorems.hex_99.hex_fa.Thm_ThreeSum_LightDownsetAddress_program_meets
import Theorems.hex_4c.hex_ca.Thm_ThreeSum_LightDownsetSize_program_meets
import Theorems.hex_cf.hex_30.Thm_ThreeSum_LightExplicitSum_program_meets
import Theorems.hex_2b.hex_31.Thm_ThreeSum_LightLeafSum_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_de.hex_b7.Thm_ThreeSum_LightMaskMinimum_program_meets
import Theorems.hex_43.hex_2a.Thm_ThreeSum_LightMaskUnion_program_meets
import Theorems.hex_fa.hex_3e.Thm_ThreeSum_LightQueryBox_program_meets
import Theorems.hex_93.hex_9d.Thm_ThreeSum_LightQueryEnumeration_program_meets
import Theorems.hex_dd.hex_16.Thm_ThreeSum_LightQueryWeights_program_meets
import Theorems.hex_65.hex_a9.Thm_ThreeSum_LightRadixKeys_program_meets
import Theorems.hex_b7.hex_c5.Thm_ThreeSum_LightRadixRows_program_meets
import Theorems.hex_79.hex_39.Thm_ThreeSum_LightReportingAffine_program_meets
import Definitions.hex_19.hex_10.Def_WeightedCache3SUM_Alias_a2917ec7b7f9f23f
import Definitions.hex_34.hex_de.Def_WeightedCache3SUM_Alias_fc697fae61d94ff7
import Definitions.hex_c1.hex_c7.Def_WeightedCache3SUM_Alias_bb907f0b533f0452
import Definitions.hex_f3.hex_a9.Def_WeightedCache3SUM_Alias_fb2417efddae0cb5
import Definitions.hex_c0.hex_e7.Def_WeightedCache3SUM_Alias_7f1c96094f5b1c13
import Definitions.hex_10.hex_e4.Def_WeightedCache3SUM_Alias_00b35c3259394183
import Theorems.hex_5a.hex_2d.Thm_ThreeSum_LightReportingFilter_program_meets
import Definitions.hex_3e.hex_c7.Def_WeightedCache3SUM_Alias_781f7abf8592a079
import Theorems.hex_94.hex_66.Thm_ThreeSum_LightReportingGather_program_meets
import Theorems.hex_30.hex_1a.Thm_ThreeSum_LightReportingPackKeys_program_meets
import Definitions.hex_2d.hex_0e.Def_WeightedCache3SUM_Alias_8a2cd73670b38080
import Definitions.hex_98.hex_a1.Def_WeightedCache3SUM_Alias_f4a3749c14d0f5f9
import Definitions.hex_b3.hex_e1.Def_WeightedCache3SUM_Alias_a2387e9e7b890e99
import Definitions.hex_58.hex_92.Def_WeightedCache3SUM_Alias_a02564c7d1f1443e
import Theorems.hex_9d.hex_f2.Thm_ThreeSum_LightReportingSuffixBoxes_program_meets
import Definitions.hex_95.hex_9f.Def_WeightedCache3SUM_Alias_1d08961f6f3268cd
import Definitions.hex_75.hex_47.Def_WeightedCache3SUM_Alias_b15542bf609bcf98
import Definitions.hex_4d.hex_6a.Def_WeightedCache3SUM_Alias_362a3b2d8940306a
import Definitions.hex_f0.hex_1b.Def_WeightedCache3SUM_Alias_40e937d67ef507b4
import Definitions.hex_9a.hex_d5.Def_WeightedCache3SUM_Alias_dfc7d85d435022ae
import Definitions.hex_29.hex_38.Def_WeightedCache3SUM_Alias_c19df7a51d8d0351
import Theorems.hex_82.hex_8f.Thm_ThreeSum_LightSign_program_meets
import Theorems.hex_ef.hex_6a.Thm_ThreeSum_LightSignedBoxSetup_program_meets
import Theorems.hex_38.hex_99.Thm_ThreeSum_LightSignedLeafGeneral_program_meets
import Theorems.hex_de.hex_e3.Thm_ThreeSum_LightSignedLeafTable_program_meets
import Theorems.hex_26.hex_bf.Thm_ThreeSum_LightSignedLeaf_program_meets
import Theorems.hex_12.hex_1e.Thm_ThreeSum_LightSparseQuery_program_meets
import Theorems.hex_08.hex_c4.Thm_ThreeSum_LightStageLookup_program_meets
import Theorems.hex_e6.hex_79.Thm_ThreeSum_LightSubsetEnumerationSetup_program_meets
import Theorems.hex_7d.hex_72.Thm_ThreeSum_LightSubsetEnumeration_program_meets
import Theorems.hex_da.hex_b9.Thm_ThreeSum_LightSubsetSetup_program_meets
import Theorems.hex_b2.hex_27.Thm_ThreeSum_LightWeightedEnumeration_program_meets
import Theorems.hex_bf.hex_60.Thm_ThreeSum_LightZetaCell_program_meets
import Theorems.hex_0f.hex_9f.Thm_ThreeSum_LightZetaPass_program_meets
import Theorems.hex_9c.hex_d3.Thm_ThreeSum_LightZetaStages_program_meets
import Theorems.hex_ad.hex_3d.Thm_ThreeSum_ReportingHostPairSegments_program_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightReportingPositiveMasks
open Light Finset ThreeSum.SubsetAddress
open BlockRows BlockIndexedQuery BlockForced StoredReporting GlobalEncoding LocalCoverBounds RawIncidences RawReporting
open LightBlockChildrenIndexed ReportingHostPositive
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem ThreeSum.LightReportingPositiveMasks.program_meets_w3sum_ac885d1 {μ : ℕ → ℤ} {h J k indices srcL srcR dstL dstR d : ℕ}
    (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pre : List (Finset (Fin (512*h)))) (hk : k < J)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hindices : indices+(selectedIndices I w pre hk).length ≤ lim.space)
    (hsrcL : srcL+groupSize h ≤ lim.space) (hsrcR : srcR+groupSize h ≤ lim.space)
    (hdstL : dstL+(selectedIndices I w pre hk).length ≤ lim.space)
    (hdstR : dstR+(selectedIndices I w pre hk).length ≤ lim.space)
    (hsepIL : Apart indices (selectedIndices I w pre hk).length dstL (selectedIndices I w pre hk).length)
    (hsepIR : Apart indices (selectedIndices I w pre hk).length dstR (selectedIndices I w pre hk).length)
    (hsepLL : Apart srcL (groupSize h) dstL (selectedIndices I w pre hk).length)
    (hsepRL : Apart srcR (groupSize h) dstL (selectedIndices I w pre hk).length)
    (hsepRR : Apart srcR (groupSize h) dstR (selectedIndices I w pre hk).length)
    (hsepOut : Apart dstL (selectedIndices I w pre hk).length dstR (selectedIndices I w pre hk).length)
    (hreadI : SegN μ indices (selectedIndices I w pre hk))
    (hreadL : SegN μ srcL ((childPrefixes w.2.2 pre hk).map fun next =>
      subsetMask (leftPrefix (k+1) (prefixRows (J := J) next))))
    (hreadR : SegN μ srcR ((childPrefixes w.2.2 pre hk).map fun next =>
      subsetMask (rightPrefix (k+1) (outputRows w.2.2) (prefixRows (J := J) next))))
    (hword : ((2^(J*(512*h)+1) : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim LightReportingGatherPair.program 1 d
      [indices,srcL,srcR,(selectedIndices I w pre hk).length,groupSize h,dstL,dstR]
      μ (LightReportingGatherPair.time (selectedIndices I w pre hk).length)
      (fun _ ν =>
        SegN ν dstL ((positiveChildren I w pre hk).map fun next =>
          subsetMask (leftPrefix (k+1) (prefixRows (J := J) next))) ∧
        SegN ν dstR ((positiveChildren I w pre hk).map fun next =>
          subsetMask (rightPrefix (k+1) (outputRows w.2.2) (prefixRows (J := J) next))) ∧
        SameOutside2 μ ν dstL (selectedIndices I w pre hk).length dstR (selectedIndices I w pre hk).length) := by sorry
