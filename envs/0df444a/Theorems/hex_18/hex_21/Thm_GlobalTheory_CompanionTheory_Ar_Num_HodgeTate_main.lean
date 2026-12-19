-- Prove2me | Theorems.hex_18.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Num_HodgeTate_main
-- name    : GlobalTheory.CompanionTheory.Ar.Num.HodgeTate.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T05:13:32.991858+00:00
-- url     : https://prove2.me/theorems/18219bce-feb0-5317-a4fc-c7e76e51e273
-- title:
--   Hodge Tate: main
-- statement:
--   The Hodge Tate construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeLieBundleIntersection.lean#L33-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeLieBundleIntersection.lean#L33-L72

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_69.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementAStatement
import Definitions.hex_3a.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementDStatement
import Definitions.hex_64.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleExtensionIntersectionStatement
import Definitions.hex_99.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericLinearEquivStatement
import Definitions.hex_02.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeLieBundleIntersection
import Theorems.hex_13.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_BundleOps_main
import Theorems.hex_e1.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_CkPullBirat_main
import Theorems.hex_e5.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CommonFlag_main
import Theorems.hex_11.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_FlagPairOfFrames_main
import Theorems.hex_7c.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Num_BundleOfFamily_main
import Theorems.hex_b1.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Num_CkTransport_main
import Theorems.hex_d3.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Num_Cocycle_main
import Theorems.hex_99.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Num_Constants_main
import Theorems.hex_ea.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Num_CutClosed_main
import Theorems.hex_56.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagModelJoinLeft_main
import Theorems.hex_43.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagModelJoinRight_main
import Theorems.hex_f3.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeExt_main
import Theorems.hex_d6.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeKernel_main
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main
import Theorems.hex_02.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeSchanuel_main
import Theorems.hex_8e.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_PairNumberPullback_main
import Theorems.hex_e7.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullExists_main
import Theorems.hex_d6.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullFlagFrame_main
import Theorems.hex_18.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullFlagPair_main
import Theorems.hex_ad.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullSubQuot_main
import Theorems.hex_aa.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotAdd_main
import Theorems.hex_db.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotEquivIso_main
import Theorems.hex_08.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotExactMiddle_main
import Theorems.hex_34.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotIsoCk_main
import Theorems.hex_f2.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Num_ScalarFlags_main
import Theorems.hex_52.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotCk_main
import Theorems.hex_13.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotFlags_main
import Theorems.hex_32.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_RootIndep_main
import Theorems.hex_be.hex_5f.Thm_GlobalTheory_CompanionTheory_ChernFlagPairRootPolynomial_main
import Theorems.hex_d2.hex_dd.Thm_GlobalTheory_CompanionTheory_CommAlg_BlowUpFibre_main
import Theorems.hex_88.hex_e1.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagIndependence_main
import Theorems.hex_a9.hex_d6.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagModelValue_main
import Theorems.hex_21.hex_bf.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagPlainValue_main
import Theorems.hex_7b.hex_ef.Thm_GlobalTheory_CompanionTheory_CommAlg_JoinPullbackAlt_main
import Theorems.hex_fe.hex_54.Thm_P2M_GroundTheory_Heights__Heights_GramPivotProduct_main_cb7868b60e1a
import Theorems.hex_c7.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_main_6557a1457b08
import Theorems.hex_c4.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Model_SpreadHomSectionsLoc_main_de3e7704d2b0
import Theorems.hex_32.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_main_e040666f8a69
import Theorems.hex_01.hex_6b.Thm_PositivityTheory_Xgn_A_pull_line_main
import Theorems.hex_21.hex_5a.Thm_ReciprocityTheory_GeometryOfNumbersTheory_SimplexSum_main
import Theorems.hex_79.hex_78.Thm_UpperTheory_Reformulated_B_Ydb6_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HodgeTate

theorem GlobalTheory.CompanionTheory.Ar.Num.HodgeTate.main : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (d r s n : ℕ) (VL : Type) [AddCommGroup VL] [Module Ω VL] (VO : Type) [AddCommGroup VO] [Module Ω VO] (VH : Type) [AddCommGroup VH] [Module Ω VH] (Lie W La : ChartBundle O (mseg x) r VL) (om omHT : ChartBundle O (mseg x) s VO) (T H : ChartBundle O (mseg x) n VH) (w : O), w ≠ 0 → GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d → LatLE O x Lie W → LatLE O x W La → IsScaled x (algebraMap O Ω w) La.lat Lie.lat → SameGeneric O x om omHT → SameGeneric O x H T → QuotExact O x La.lat W.lat H.lat T.lat om.lat omHT.lat → ∀ (k : ℕ), 1 ≤ k → k ≤ d + 1 → ∀ (q : ℕ) (L : Fin q → K → ℤ) (Q : MvPolynomial (Fin q) ℤ), Q.IsHomogeneous (d + 1 - k) → ck O x d r Lie W k L Q + ck O x d s om omHT k L Q = ck O x d n H T k L Q - (k : ℤ) * rootNum O x d r Lie (psum (Fin r) ℤ (k - 1)) L Q w := by sorry
