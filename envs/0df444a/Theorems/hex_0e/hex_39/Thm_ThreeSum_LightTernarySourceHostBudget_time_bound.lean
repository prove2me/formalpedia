-- Prove2me | Theorems.hex_0e.hex_39.Thm_ThreeSum_LightTernarySourceHostBudget_time_bound
-- name    : ThreeSum.LightTernarySourceHostBudget.time_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:23:34.39101+00:00
-- url     : https://prove2.me/theorems/0e391cd3-384d-47f0-8e55-d8ea954b206e
-- title:
--   Light Ternary Source Host Budget: time bound
-- statement:
--   The source host pays for all three product dictionaries, all emitted
--   original-position matches, and every map-separated compact bank cell.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernarySourceHostBudget.lean#L8-L39
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernarySourceHostBudget.lean#L8-L39

import Definitions.hex_9f.hex_b5.Def_Submission_ThreeSum_LightTernarySourceHost
import Definitions.hex_a6.hex_d9.Def_Submission_ThreeSum_LightTernaryParallelBudget
import Definitions.hex_f0.hex_3d.Def_Submission_ThreeSum_LightTernarySourceHostBudget
import Theorems.hex_92.hex_1e.Thm_ThreeSum_LightBalancedOffset_time_bound
import Theorems.hex_22.hex_7a.Thm_ThreeSum_LightBlockCoefficients_time_bound
import Theorems.hex_1a.hex_1c.Thm_ThreeSum_LightKaratsuba_time_bound
import Theorems.hex_c0.hex_ad.Thm_ThreeSum_LightLocalKeyRow_time_bound
import Theorems.hex_fb.hex_62.Thm_ThreeSum_LightLocalKeys_time_bound
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_f7.hex_16.Thm_ThreeSum_LightMaskHashes_time_bound
import Definitions.hex_1b.hex_50.Def_WeightedCache3SUM_Alias_957e2f25efb6cbcf
import Definitions.hex_98.hex_a5.Def_WeightedCache3SUM_Alias_a98211a6e8223f5f
import Theorems.hex_97.hex_3c.Thm_ThreeSum_LightRadixRows_time_bound
import Theorems.hex_15.hex_52.Thm_ThreeSum_LightResidueHistogram_time_bound
import Theorems.hex_a4.hex_5b.Thm_ThreeSum_LightSourceBucketBuild_time_bound
import Theorems.hex_e5.hex_38.Thm_ThreeSum_LightSourceBucketFromHistogram_time_bound
import Theorems.hex_cf.hex_d7.Thm_ThreeSum_LightSourceBucketSetup_time_bound
import Theorems.hex_d7.hex_65.Thm_ThreeSum_LightSourceResidues_time_bound
import Theorems.hex_f4.hex_7d.Thm_ThreeSum_LightTernaryGroupedSourceKeys_time_bound
import Theorems.hex_2e.hex_33.Thm_ThreeSum_LightTernaryGroupedSources_time_bound
import Theorems.hex_2e.hex_b6.Thm_ThreeSum_LightTernaryLookup_time_bound
import Theorems.hex_ce.hex_23.Thm_ThreeSum_LightTernarySourceHistogram_time_bound
import Theorems.hex_25.hex_d0.Thm_ThreeSum_LightTernarySourceKeys_time_bound
import Theorems.hex_0c.hex_10.Thm_ThreeSum_LightTernaryWeightedHistogram_time_bound
import Theorems.hex_53.hex_af.Thm_ThreeSum_LightWantedJoin_time_bound
import Theorems.hex_b1.hex_c8.Thm_ThreeSum_LightWantedSetup_time_bound

set_option autoImplicit false
open ThreeSum ThreeSum.LightTernarySourceHostBudget
open LightTernarySourceHost

theorem ThreeSum.LightTernarySourceHostBudget.time_bound (xs ys zs : List ℤ) (hxy : ys.length=xs.length) (hxz : zs.length=xs.length)
    (hm : 1≤xs.length) (p J M NL U L bank groups cap : ℕ) (input : ℕ → ℤ)
    (hcap : ∀ i<NL, LightHistogram.count
      (fun j => WantedResidueKeys.code M 0 (dictionary xs p J j))
      (WantedResidueKeys.code M 0 (input i)) (size xs J)≤cap) :
    time xs ys zs p J M NL U L bank groups input ≤
      4000*(J+1)*(size xs J+xs.length+1)+
      2000*(NL+size xs J+M+NL*cap+1)*(Nat.log 2 (U+1)+Nat.log 2 (M+1)+1)+
      1000*(L+1)*(NL*cap+groups*bank+1)+500 := by sorry
