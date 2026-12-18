-- Prove2me | Theorems.hex_13.hex_e0.Thm_P2M_GlobalTheory_UPel_HT_Gen_HeckeGen_spMap_id__596c83a66d2f
-- name    : P2M_GlobalTheory_UPel_HT_Gen_HeckeGen_spMap_id__596c83a66d2f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:27:45.159615+00:00
-- url     : https://prove2.me/theorems/13e0f5c2-3489-56a4-b304-68a1a2f9226b
-- title:
--   P2 M Global Theory UPel HT Gen Hecke Gen sp Map id  596c83a66d2f: P2 M Global Theory UPel HT Gen Hecke Gen sp Map id  596c83a66d2f
-- statement:
--   The P2 M Global Theory UPel HT Gen Hecke Gen sp Map id  596c83a66d2f construction uses the P2 M Global Theory UPel HT Gen Hecke Gen sp Map id  596c83a66d2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSpanPureDecomposition.lean#L402-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSpanPureDecomposition.lean#L402-L402

import Mathlib
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsGHeckeMapForget
import Definitions.hex_01.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericHeckeMap
import Definitions.hex_58.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeTranslateHarrisTaylorPullbackBase
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelEqGenericFibreStatement
import Definitions.hex_61.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapFiniteEtaleSurjectiveStatement
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonemptyStatement
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_ba.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSpanPureDecomposition
import Theorems.hex_30.hex_46.Thm_GlobalTheory_FlagChain_IsCov_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_da.hex_01.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_JetTr_spMap_id__32fc6f0130a5
import Theorems.hex_9f.hex_ce.Thm_P2M_GlobalTheory_DualOpen_SmallExt_spMap_id__8b007baf91a9
import Theorems.hex_2b.hex_8f.Thm_P2M_GlobalTheory_Frames_ChgOf_spMap_id__05da0a6ac2da
import Theorems.hex_01.hex_2d.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_id__b5c209050a05
import Theorems.hex_a6.hex_2e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_id__02584de24f07
import Theorems.hex_f9.hex_bb.Thm_P2M_GlobalTheory_LevActs_spMap_id__aabab4003479
import Theorems.hex_8b.hex_5b.Thm_P2M_GlobalTheory_LevelCover_spMap_id__a96cf4ec904c
import Theorems.hex_fb.hex_e7.Thm_P2M_GlobalTheory_LevelFibre_spMap_id__1667273981db
import Theorems.hex_3c.hex_e5.Thm_P2M_GlobalTheory_PowGerm_UnivJets_spMap_id__2f109eb4c8e4
import Theorems.hex_3d.hex_0a.Thm_P2M_GlobalTheory_SiegAct_spMap_id__2dc5a5a6f0b3
import Theorems.hex_bb.hex_33.Thm_P2M_GlobalTheory_SiegTanShift_spMap_id__c173cb5a9041
import Theorems.hex_1d.hex_50.Thm_P2M_GlobalTheory_SiegelSqrt_spMap_id__da1d1c171616
import Theorems.hex_7a.hex_d1.Thm_P2M_GlobalTheory_UPel_HT_RepTangent_spMap_id__a6b4f1adaf0b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.Gen.HeckeGen
variable {p : ℕ} [Fact p.Prime] {D : Datum p}
open MonObj HeckeRestrict
variable {R : Type} [CommRing R]
variable [Algebra ℚ R]

theorem P2M_GlobalTheory_UPel_HT_Gen_HeckeGen_spMap_id__596c83a66d2f : spMap (RingHom.id R) = 𝟙 (Sp R) := by sorry

alias «GlobalTheory».«UPel».«HT».«Gen».«HeckeGen».«spMap_id'» := P2M_GlobalTheory_UPel_HT_Gen_HeckeGen_spMap_id__596c83a66d2f
