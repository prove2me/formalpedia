-- Prove2me | Theorems.hex_37.hex_de.Thm_ThreeSum_LightReportingCatalogIndex_program_meets_w3sum_ac885d1
-- name    : ThreeSum.LightReportingCatalogIndex.program_meets_w3sum_ac885d1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T16:28:40.80791+00:00
-- url     : https://prove2.me/theorems/37dede80-c8af-40fa-be38-301cd8442a3c
-- title:
--   Light Reporting Catalog Index: program meets
-- statement:
--   The Light Reporting Catalog Index construction uses the program meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightReportingCatalogIndex.lean#L40-L150
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightReportingCatalogIndex.lean#L40-L150

import Definitions.hex_7b.hex_7e.Def_Submission_ThreeSum_LightReportingPrefixCatalog
import Definitions.hex_67.hex_f9.Def_Submission_ThreeSum_LightReportingSortedCatalog
import Definitions.hex_51.hex_06.Def_Submission_ThreeSum_LightReportingCatalogIndex
import Theorems.hex_4f.hex_10.Thm_ThreeSum_LightBlockBoxes_program_meets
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
import Theorems.hex_30.hex_1a.Thm_ThreeSum_LightReportingPackKeys_program_meets
import Definitions.hex_2d.hex_0e.Def_WeightedCache3SUM_Alias_8a2cd73670b38080
import Definitions.hex_98.hex_a1.Def_WeightedCache3SUM_Alias_f4a3749c14d0f5f9
import Definitions.hex_b3.hex_e1.Def_WeightedCache3SUM_Alias_a2387e9e7b890e99
import Definitions.hex_58.hex_92.Def_WeightedCache3SUM_Alias_a02564c7d1f1443e
import Theorems.hex_9d.hex_f2.Thm_ThreeSum_LightReportingSuffixBoxes_program_meets
import Definitions.hex_95.hex_9f.Def_WeightedCache3SUM_Alias_1d08961f6f3268cd
import Definitions.hex_75.hex_47.Def_WeightedCache3SUM_Alias_b15542bf609bcf98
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
open ThreeSum ThreeSum.LightReportingCatalogIndex
open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open ReportingHostPrefixOrder ReportingHostSuffix LightReportingSuffixCatalog
open LightReportingPrefixCatalog
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
variable {lim : Limits}

theorem ThreeSum.LightReportingCatalogIndex.program_meets_w3sum_ac885d1 {μ : ℕ → ℤ}
    {h J k cut boxCut baseL baseR srcS pairL pairR stageL stageR ptrBase boxBase maskBase indexBase work B D d : ℕ}
    (hk : k ≤ J) (f g : Finset (Fin (J*(512*h))) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hcut : cut ≤ J*(512*h)) (hboxCut : boxCut ≤ (J-k)*(512*h))
    (hdataL : baseL+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ srcS)
    (hdataR : baseR+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ srcS)
    (hS : srcS+(512*h).choose h ≤ pairL)
    (hL : pairL+LightReportingPrefixArrays.localCount (512*h) h ≤ pairR)
    (hR : pairR+LightReportingPrefixArrays.localCount (512*h) h ≤ stageL)
    (hstageL : LightRadixKeys.space stageL (LightReportingPrefixArrays.localCount (512*h) h) k ≤ stageR)
    (hstageR : LightRadixKeys.space stageR (LightReportingPrefixArrays.localCount (512*h) h) k ≤ ptrBase)
    (hptr : ptrBase+count h k ≤ boxBase)
    (hbox : boxBase+count h k*stride ((J-k)*(512*h)) boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap ((J-k)*(512*h)) boxCut ≤ work)
    (hindex : maskBase ≤ indexBase) (hindexEnd : indexBase+count h k ≤ work)
    (hpairSpace : work+2*(512*h)+2 ≤ lim.space)
    (hspace : work+1+tableSize (J*(512*h))+(J*(512*h)+1) ≤ lim.space)
    (hsortSpace : work+count h k ≤ lim.space)
    (hpowWord : ((2^(512*h+1) : ℕ) : ℤ) ≤ lim.word)
    (hkeysWord : (LightRadixKeys.word (2^(512*h)) (2^(512*h)) k : ℤ) ≤ lim.word)
    (hword : (((J*(512*h)+1)*2^(J*(512*h)+1) : ℕ) : ℤ) ≤ lim.word)
    (hindexWord : (LightReportingSortedCatalog.word (J*(512*h)) (count h k) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^((J-k)*(512*h))*
      ((2^((J-k)*(512*h))*B)*(2^((J-k)*(512*h))*D)) : ℕ) : ℤ) ≤ lim.word)
    (hpre : k*h+boxCut ≤ cut)
    (hf : ∀ S, S.card ≤ cut → |f S| ≤ B) (hg : ∀ S, S.card ≤ cut → |g S| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f (J*(512*h)))
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g (J*(512*h)))
    (hdPair : d+512*h+k+6 ≤ lim.depth) (hd : d+J*(512*h)+15 ≤ lim.depth)
    (hdSort : d+Nat.clog 2 (count h k)+3 ≤ lim.depth) :
    Meets lim program 51 d
      [J*(512*h),cut,boxCut,(J-k)*(512*h),(J-k)*(512*h),k*(512*h),baseL,baseR,
        512*h,h,k,srcS,pairL,pairR,stageL,stageR,ptrBase,boxBase,maskBase,work,indexBase]
      μ (time h J k boxCut)
      (fun r μ' =>
        r = (stageL+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k : ℕ) ∧
        μ' (stageL+LightRadixKeys.offset (LightReportingPrefixArrays.localCount (512*h) h) k) = (count h k : ℤ) ∧
        SegN μ' ptrBase (List.ofFn fun i : Fin (count h k) =>
          boxBase+i.val*stride ((J-k)*(512*h)) boxCut) ∧
        (∀ i < count h k, LightBoxStages.StoredThrough μ'
          (boxBase+i*stride ((J-k)*(512*h)) boxCut) boxCut
          (leafWeight (block_fit hk) f g ((J-k)*(512*h)) (preL h J k i) (preR h J k i))
          ((J-k)*(512*h))) ∧
        LightZetaStages.StoredThrough μ' baseL cut f (J*(512*h)) ∧
        LightZetaStages.StoredThrough μ' baseR cut g (J*(512*h)) ∧
        (∃ S : List ℤ, Seg μ' indexBase S ∧
          S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J k) (count h k)) ∧
          S.Pairwise (· ≤ ·)) ∧
        Kept μ μ' srcS) := by sorry
