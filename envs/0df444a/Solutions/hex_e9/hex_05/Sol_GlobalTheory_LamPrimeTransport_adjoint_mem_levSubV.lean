-- Prove2me | solution 1 for GlobalTheory.LamPrimeTransport.adjoint_mem_levSubV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:03:29.066055+00:00
-- url     : https://prove2.me/submissions/5d8f15ab-41c1-44ca-b869-d71ab7f24125

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_54.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaAdjointAtLiftEqLowestKTypeRestriction
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_ec.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterConjugate
import Definitions.hex_4f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateLiftLinearIsometry
import Definitions.hex_ab.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThGEquiv
import Definitions.hex_03.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GWEqChiSmul
import Definitions.hex_a6.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExtVMemLevSubVOfLift
import Definitions.hex_c9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaPToLiftReal
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_30.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LambdaPrimeEqLambdaThree
import Theorems.hex_db.hex_c7.Thm_GlobalTheory_LamPrimeTransport_adjoint_eigen
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_89.hex_a4.Thm_Formalism_IndefR_Lev_levChi_ne_zero
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_53.hex_bc.Thm_GlobalTheory_FormEigenW_gW_eq_chi_smul
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2b.hex_02.Thm_GlobalTheory_StepLifts_lifts_exist
import Theorems.hex_0d.hex_d1.Thm_GlobalTheory_ThetaGoodEquiv_thG_equiv
import Theorems.hex_a7.hex_bf.Thm_GlobalTheory_extV_mem_levSubV_of_lift
import Theorems.hex_74.hex_e9.Thm_GlobalTheory_gW_norm_eq
import Theorems.hex_c8.hex_b8.Thm_GlobalTheory_translate_lift_linear_isometry
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftRows
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
open GlobalTheory GlobalTheory.LamPrimeTransport
set_option maxHeartbeats 400000
namespace GlobalTheory.LamPrimeTransport
theorem _root_.solution {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (hLev : R.toLevCh.Is A.μ0)
    (hMod : R.IsModels) (hThP : R.IsThP) (hgr : R.grp_record) (hv : A.v0 = InfinitePlace.mk D.what₂.embLL)
    (i : Fin D.R.m) (t : T) (P : LevelP R.Pg D.R.r ℂ) (w : (R.HW i (sg0 D A)).H)
    (hw : (R.HW i (sg0 D A)).e w ∈ Mult R.θ (R.MW i (sg0 D A)) (levS _ (R.βW i) (R.datWp i P.conj))
      (levChi _ (R.βW i) (R.datWp i P.conj))) :
    R.extV i t (LinearMap.adjoint (R.thG i t) w) ∈ RecTie.levSubV (Vc D i) (R.cV i).W (levS _ (R.βV i) (RecTie.datVP R i t P))
      (levChi _ (R.βV i) (RecTie.datVP R i t P)) := by
  apply GlobalTheory.extV_mem_levSubV_of_lift R i t P
  intro g0 κ hκ h
  have hT := GlobalTheory.translate_lift_linear_isometry R hLev hMod i t g0.1 κ hκ
  rcases hT with ⟨S, hSn, hSe⟩
  have hL := (GlobalTheory.StepLifts.lifts_exist R hLev i).2 g0.1
  rcases hL with ⟨κ', hκ'⟩
  have hB := GlobalTheory.ThetaGoodEquiv.thG_equiv R hLev hMod hThP hgr hv i t g0.1 κ κ' hκ hκ' S hSe
  have hCw := GlobalTheory.FormEigenW.gW_eq_chi_smul R hLev hMod i (sg0 D A) P.conj w hw ⟨g0.1, g0.2⟩
  have hU : ∀ x, ‖R.gW i (sg0 D A) (R.eG.symm g0.1) x‖ = ‖x‖ :=
    GlobalTheory.gW_norm_eq R hMod.HW hMod.gW hMod.νW i _ _
  have hE := adjoint_eigen (R.thG i t) S _ hSn hU hB hCw
  have e1 := congrFun (congrArg (R.extV i t) hE) h
  have e2 := hSe (LinearMap.adjoint (R.thG i t) w) h
  have e3 : R.extV i t (((P.conj.chi ⟨g0.1, g0.2⟩ : ℂˣ) : ℂ) • LinearMap.adjoint (R.thG i t) w) h =
      ((P.conj.chi ⟨g0.1, g0.2⟩ : ℂˣ) : ℂ) • R.extV i t (LinearMap.adjoint (R.thG i t) w) h :=
    congrFun ((R.extV i t).map_smul _ _) h
  have hc : ((P.conj.chi ⟨g0.1, g0.2⟩ : ℂˣ) : ℂ) = (((P.chi g0 : ℂˣ) : ℂ))⁻¹ := by
    change (((P.chi⁻¹) g0 : ℂˣ) : ℂ) = _
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  have hlc : levChi _ (R.βV i) (flagL (R.datVt i t)) κ ≠ 0 := levChi_ne_zero _ _
  have e4 := e2.symm.trans (e1.trans e3)
  exact (smul_inv_smul₀ hlc _).symm.trans ((congrArg (levChi _ (R.βV i) (flagL (R.datVt i t)) κ • ·) e4).trans
    (congrArg (fun c : ℂ => levChi _ (R.βV i) (flagL (R.datVt i t)) κ • (c • R.extV i t (LinearMap.adjoint (R.thG i t) w) h)) hc))
end GlobalTheory.LamPrimeTransport
