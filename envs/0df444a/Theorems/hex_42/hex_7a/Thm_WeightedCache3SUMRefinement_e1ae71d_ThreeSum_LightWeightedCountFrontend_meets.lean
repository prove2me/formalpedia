-- Prove2me | Theorems.hex_42.hex_7a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCountFrontend_meets
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedCountFrontend.meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T11:12:31.672823+00:00
-- url     : https://prove2.me/theorems/427a865a-a474-4064-9662-0e08730e8124
-- title:
--   meets
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/CountFrontend.lean#L61-L171
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/CountFrontend.lean#L61-L171

import Definitions.hex_65.hex_60.Def_Submission_ThreeSum_ReportingHostRelocation
import Definitions.hex_9b.hex_40.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GroupBankResources
import Definitions.hex_c9.hex_f3.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_WantedRows
import Definitions.hex_14.hex_79.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_CountFrontend
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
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
import Theorems.hex_64.hex_79.Thm_ThreeSum_ReportingHostRelocation_meets
import Theorems.hex_cf.hex_40.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightCacheEnumeration_meets
import Theorems.hex_79.hex_69.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedBankAssembly_meets
import Theorems.hex_00.hex_fd.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCost_meets
import Theorems.hex_dd.hex_f3.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedEulerMetadata_meets
import Theorems.hex_c5.hex_e0.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGroupBankStep_meets
import Theorems.hex_54.hex_2b.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGroupedBanks_meets
import Theorems.hex_1b.hex_c2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearDigits_meets
import Theorems.hex_bc.hex_b8.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearEnumerationMain_meets
import Theorems.hex_7a.hex_58.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearSourceWords_meets
import Theorems.hex_cf.hex_61.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearSource_meets
import Theorems.hex_36.hex_6f.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedPredecessorTable_meets
import Theorems.hex_0e.hex_5a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedPredecessor_meets
import Theorems.hex_b5.hex_68.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedPreparedState_Snapshot_meets
import Theorems.hex_ee.hex_13.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedWantedRowDispatch_meets

set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedCountFrontend
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.WeightedBankEnumeration (cacheCost)
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages ThreeSum.WeightedBankStageModel
open ThreeSum.LightWeightedNearPair ThreeSum.LightWeightedWantedRowDispatch ThreeSum.LightWeightedPreparedState
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedCountFrontend.meets {lim : Limits} {N bankPowers keyBase groups fsource gsource fbase gbase hbase out caps records count dst d V t : ℕ}
    (f g : Config) (Qstar : TritWord N) (Q : ℕ→TritWord N) (group : ℕ→ℕ)
    (F G : ℕ→TritWord N→ℤ) (E : Enumeration N f.T f.nb) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (ha : f.bank+f.nb≤keyBase) (hfs : fsource+groups*f.nb≤keyBase) (hgs : gsource+groups*f.nb≤keyBase)
    (hmeta : keyBase+4*f.nb≤bankPowers) (hpows : bankPowers+(2*N+1)≤fbase)
    (hfg : fbase+groups*((N+1)*f.nb)≤gbase) (hgh : gbase+groups*((N+1)*f.nb)≤hbase)
    (hHdst : hbase+groups*((N+1)*f.nb)≤dst)
    (hword : ((f.nb+2^(2*N+1)+16 : ℕ) : ℤ)≤lim.word)
    (hNword : 2*(N : ℤ)+3≤lim.word) (hgroupsWord : (groups : ℤ)+1≤lim.word)
    (hcodes : ∀ j<f.nb, μ (f.bank+j)=(address (E.word j) : ℤ))
    (hsourceF : ∀ g<groups, ∀ j<f.nb, μ (fsource+g*f.nb+j)=F g (E.word j))
    (hsourceG : ∀ g<groups, ∀ j<f.nb, μ (gsource+g*f.nb+j)=G g (E.word j))
    (hsorted : ∀ j k, j<k → k<f.nb → address (E.word j)<address (E.word k))
    (hF : ∀ g<groups, ∀ R, |F g R|≤(V : ℤ)) (hG : ∀ g<groups, ∀ R, |G g R|≤(V : ℤ))
    (hforwardWord : 4*((4^N*V : ℕ) : ℤ)+3≤lim.word)
    (hproductWord : (LightWeightedBankAssembly.valueBound N V : ℤ)≤lim.word)
    (hinverseWord : 4*((4^N*LightWeightedBankAssembly.valueBound N V : ℕ) : ℤ)+3≤lim.word)
    (hL : f.L≤2*N) (hn : f.nb<2^f.L)
    (hrecords : records+3*count≤keyBase) (hdst : dst+count≤f.a) (hspace : f.a≤lim.space)
    (hreadGroup : ∀ j<count, μ (records+3*j+2)=(group j : ℤ))
    (hreadQ : ∀ j<count, μ (records+3*j+1)=(address (Q j) : ℤ))
    (hgroup : ∀ j<count, group j<groups) (hRank : ∀ j<count, cacheCost (Q j)=cacheCost Qstar)
    (hcountWord : (count : ℤ)+1≤lim.word)
    (hstrideWord : (((N+1)*f.nb : ℕ) : ℤ)≤lim.word) (htailWord : ((N*f.nb : ℕ) : ℤ)≤lim.word)
    (hplan : ∀ j<count, Plan lim out (hbase+group j*((N+1)*f.nb)) caps
      (sourceConfig f fbase ((N+1)*f.nb) (N*f.nb) (group j))
      (sourceConfig g gbase ((N+1)*f.nb) (N*f.nb) (group j))
      (Q j) E (F (group j)) (G (group j)))
    (htime : ∀ j<count, LightWeightedPreparedWanted.time
      (sourceConfig f fbase ((N+1)*f.nb) (N*f.nb) (group j))
      (sourceConfig g gbase ((N+1)*f.nb) (N*f.nb) (group j)) (Q j)≤t)
    (hd : d+3*N+f.L+16≤lim.depth) :
    Meets lim program 63 d
      (args f g Qstar bankPowers keyBase groups fsource gsource fbase gbase hbase out caps records count dst)
      μ (time groups N f.L f.nb count t)
      (fun _ ν => Kept μ ν keyBase ∧ ∀ j<count, ν (dst+j)=LightWeightedWantedRows.score F G group Q j) := by sorry
