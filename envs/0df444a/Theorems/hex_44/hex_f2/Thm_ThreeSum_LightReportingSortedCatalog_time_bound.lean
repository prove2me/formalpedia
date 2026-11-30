-- Prove2me | Theorems.hex_44.hex_f2.Thm_ThreeSum_LightReportingSortedCatalog_time_bound
-- name    : ThreeSum.LightReportingSortedCatalog.time_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:05:20.46341+00:00
-- url     : https://prove2.me/theorems/44f201e2-4037-4c2f-96c2-56ac0c990a3f
-- title:
--   Light Reporting Sorted Catalog: time bound
-- statement:
--   The Light Reporting Sorted Catalog construction uses the time bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightReportingSortedCatalog.lean#L89-L92
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightReportingSortedCatalog.lean#L89-L92

import Definitions.hex_31.hex_ef.Def_Submission_ThreeSum_LightReportingPackKeys
import Definitions.hex_88.hex_3a.Def_Submission_ThreeSumApsp_Lang_Lib_MergeSort
import Definitions.hex_67.hex_f9.Def_Submission_ThreeSum_LightReportingSortedCatalog
import Definitions.hex_78.hex_36.Def_WeightedCache3SUM_Alias_395153661a990775
import Theorems.hex_0f.hex_f4.Thm_ThreeSum_LightBoxSum_time_bound
import Theorems.hex_e2.hex_1e.Thm_ThreeSum_LightCanonicalBoxSum_time_bound
import Theorems.hex_2a.hex_16.Thm_ThreeSum_LightDownsetAddress_time_bound
import Theorems.hex_4a.hex_19.Thm_ThreeSum_LightDownsetSize_time_bound
import Theorems.hex_3b.hex_72.Thm_ThreeSum_LightExplicitSum_time_bound
import Theorems.hex_3e.hex_03.Thm_ThreeSum_LightLeafSum_time_bound
import Theorems.hex_2d.hex_d5.Thm_ThreeSum_LightMaskMinimum_time_bound
import Theorems.hex_d0.hex_31.Thm_ThreeSum_LightMaskUnion_time_bound
import Theorems.hex_d8.hex_aa.Thm_ThreeSum_LightQueryBox_time_bound
import Theorems.hex_ee.hex_c0.Thm_ThreeSum_LightQueryEnumeration_time_bound
import Theorems.hex_23.hex_6d.Thm_ThreeSum_LightQueryWeights_time_bound
import Definitions.hex_98.hex_a5.Def_WeightedCache3SUM_Alias_a98211a6e8223f5f
import Theorems.hex_97.hex_3c.Thm_ThreeSum_LightRadixRows_time_bound
import Theorems.hex_28.hex_e7.Thm_ThreeSum_LightReportingPairRows_time_bound
import Theorems.hex_44.hex_8e.Thm_ThreeSum_LightReportingPrefixArrays_time_bound
import Theorems.hex_3a.hex_d5.Thm_ThreeSum_LightReportingSuffixBatch_time_bound
import Definitions.hex_11.hex_9d.Def_WeightedCache3SUM_Alias_aee3f2a8e7e7d37a
import Theorems.hex_6c.hex_7f.Thm_ThreeSum_LightReportingSuffixCatalog_time_bound
import Theorems.hex_9c.hex_68.Thm_ThreeSum_LightReportingSuffixCell_time_bound
import Theorems.hex_ce.hex_1a.Thm_ThreeSum_LightReportingSuffixSetup_time_bound
import Definitions.hex_b5.hex_0c.Def_WeightedCache3SUM_Alias_306830be6786141e
import Theorems.hex_0d.hex_d8.Thm_ThreeSum_LightSignedBoxSetup_time_bound
import Theorems.hex_4c.hex_d6.Thm_ThreeSum_LightSignedLeafBatch_time_bound
import Theorems.hex_54.hex_a4.Thm_ThreeSum_LightSignedLeafCell_time_bound
import Theorems.hex_6b.hex_a6.Thm_ThreeSum_LightSignedLeafGeneral_time_bound
import Theorems.hex_58.hex_e9.Thm_ThreeSum_LightSignedLeafTable_time_bound
import Theorems.hex_9a.hex_51.Thm_ThreeSum_LightSignedLeaf_time_bound
import Theorems.hex_bd.hex_b4.Thm_ThreeSum_LightSparseQuery_time_bound
import Theorems.hex_64.hex_5b.Thm_ThreeSum_LightStageLookup_time_bound
import Theorems.hex_12.hex_46.Thm_ThreeSum_LightSubsetEnumerationSetup_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_aa.hex_56.Thm_ThreeSum_LightSubsetSetup_time_bound
import Theorems.hex_7e.hex_b4.Thm_ThreeSum_LightZetaBatch_time_bound
import Theorems.hex_7a.hex_d1.Thm_ThreeSum_LightZetaCell_time_bound
import Definitions.hex_9d.hex_6e.Def_WeightedCache3SUM_Alias_223d9caf4e7f660b
import Definitions.hex_2f.hex_5f.Def_WeightedCache3SUM_Alias_c2a1891cab57c5b2

set_option autoImplicit false
open ThreeSum ThreeSum.LightReportingSortedCatalog
open Light ThreeSum.LightPascal ThreeSum.LightSubsetAddress ReportingHostPackedCatalog
variable {lim : Limits}

theorem ThreeSum.LightReportingSortedCatalog.time_bound (W n : ℕ) : time W n ≤ 200*(W+1)+200*(n+1)*(Nat.clog 2 n+1) := by sorry
