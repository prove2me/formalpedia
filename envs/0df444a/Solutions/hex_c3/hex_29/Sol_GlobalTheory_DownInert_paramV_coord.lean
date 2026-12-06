-- Prove2me | solution 1 for GlobalTheory.DownInert.paramV_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:10:31.430232+00:00
-- url     : https://prove2.me/submissions/4611c056-5e8d-4a1d-a120-9a9540514e08

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_ac.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedHeckeVacuumLargerEqSmallerStatement
import Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeOperatorMoveAcrossInvariantBilinear
import Definitions.hex_be.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumInertPlaceStandardCayleyPairStatement
import Definitions.hex_44.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InertUnitaryCosetSymmetryHeckeEvenStatement
import Definitions.hex_91.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitarySatakeTransformEqOfBaseChangeSatakeParame
import Definitions.hex_51.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralFundamentalDomainRightTranslateInvari
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHyperspecialSubgroupAtPlaceIffLocalStabilizer
import Definitions.hex_e1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseChangeThetaLiftSatakeParameterEqAddSegmentStatement
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeTransformEqAtThetaLiftOfVacuumEqStatement
import Definitions.hex_68.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalDualPairSwapHermitianAdjoint
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsParamFunVIffIsSysParamDOfLevel
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_fb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationOfMemNotMemSq
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminedByLowTypes
import Definitions.hex_dc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsParamDefinite
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaIntegralConjCuspFormParameterTransfer
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_1a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeConjPlaceEqDualLabel
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharValueInertPlaceAndSegment
import Definitions.hex_3f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableContAut
import Theorems.hex_ba.hex_c8.Thm_GlobalTheory_DownInert_paramFun_definite
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ac.hex_2b.Thm_GlobalTheory_BadShare_good_iff
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_DownLift_Params_good_iff
import Theorems.hex_18.hex_e8.Thm_GlobalTheory_DownLift_Params_under_mem_badPl
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace ComplexOrder
open GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar antiG)
open GlobalTheory.LGrp (bcParam)
open Formalism.UG (qV IsUnramInv GU KU IsInertAt Hecke SatU antiJ)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DownInert
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open GlobalTheory.DownLift.Params
namespace GlobalTheory.DownInert
theorem _root_.solution (R : RealDat D A Ks) {F : Face D A} (hC : GlobalTheory.Hk3.Core R F) (i : Fin D.R.m) (t : T) (h)
    (hh : GlobalTheory.Hk3.IsOpsV R i t h) (s : GlobalTheory.DownLift.Sys D) (y : (R.HV i t).H) (hy : GlobalTheory.DownLift.IsEigV R i t h s y)
    (B : GlobalTheory.LFun.Fam D.host.E) (hB : GlobalTheory.LFun.IsSysParamD D (GlobalTheory.IndefiniteRowSideFullHecke.LabelSettingScalars.badPl R t) (Vc D i).rank s B)
    (ℓ : (R.cV i).W →ₗ[ℂ] ℂ) (hℓ : (fun g => ℓ (R.extV i t y g)) ≠ 0) :
    GlobalTheory.LFun.IsParamFunV (Vc D i) (GlobalTheory.IndefiniteRowSideFullHecke.LabelSettingScalars.badPl R t) (fun g => ℓ (R.extV i t y g)) B :=
  paramFun_definite (R.cV i) (hC.models.cV i) (hC.lev.βV i) (L := R.datVt i t)
    (fun _ hPP => under_mem_badPl R t hPP) ((hC.models.HV i t).2.1.le (LinearMap.mem_range_self _ y)) s
    (fun P d hP hd => (hh P ((good_iff R t P).2 hP) _ y).symm.trans
      ((congrArg (R.HV i t).e (hy P d ((good_iff R t P).2 hP) hd)).trans (map_smul _ _ _))) B hB ℓ hℓ
end GlobalTheory.DownInert
