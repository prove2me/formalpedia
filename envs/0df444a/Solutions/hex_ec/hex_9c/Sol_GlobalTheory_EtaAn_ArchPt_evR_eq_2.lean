-- Prove2me | solution 2 for GlobalTheory.EtaAn.ArchPt.evR_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:26:46.375483+00:00
-- url     : https://prove2.me/submissions/dd72cd87-a39a-47dd-a253-4fa65057d18a

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_91.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyUnifWitnessDataOfIsUnf
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_07.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLevGrpAndSpan
import Definitions.hex_fd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaNullValueExistsUniqueNaturalLinear
import Definitions.hex_08.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FullLinearLevelCoverBaseChangeTorsor
import Definitions.hex_c3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EtaValAtExistsUniqueNatural
import Definitions.hex_e6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtaProductRuleValueEqProductFormOfTestRingStatement
import Definitions.hex_34.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormNullValEqNormThetaStatement
import Definitions.hex_1e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AhFrameFactorEqNegOnePowRiemannFormStatement
import Definitions.hex_de.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsTorusOfPeriodHermitianStatement
import Definitions.hex_33.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AppellHumbertSectionEntireWithFactorStatement
import Definitions.hex_11.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThetaFunctionTorusL2NormStatement
import Definitions.hex_bc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_FullLinearLevelEqExpPeriodsComplexPointStatement
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_RelabellingGoodEmbeddingIsTypeFnStatement
import Definitions.hex_4d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PeriodTorusIsTorusAtFrameStatement
import Definitions.hex_bd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormProdSumThetaLeExpTorusStatement
import Definitions.hex_88.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormEtaProductFormLeAtUnitFrame
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_67.hex_82.Thm_GlobalTheory_EtaForm_etaValAt_existsUnique_natural
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_T_etaProductRule_value_eq_productForm_of_testRing
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_e5.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_unique
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaAn GlobalTheory.EtaAn.ArchPt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.EtaAn.ArchPt
theorem _root_.solution {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} (hA : AllTest Xo c)
    {R : ℕ} (hR : Odd R) {J : Type} [Fintype J] {n : ℕ} {cf : J → ℤ} {xs : J → Fin n → LatMod Dw (R ^ 4)}
    {f : Rul Xo c} (hf : IsEtaRule Xo c R cf xs f) (y : FrPt Xo c (CAt σ))
    (ev : LatMod Dw (R ^ 4) → (ptO Xo y.x ⟶ Xo.univ.t.G)) (w : LatMod Dw (R ^ 4) → CAt σ)
    (hev : IsFullLev Xo (R ^ 4) y.x ev) (hw : ∀ q, IsNullVal Xo c (R ^ 2) y (ev q) (w q)) :
    evR Xo c f y = etaExpr (R ^ 4) cf xs w := by
  haveI : _root_.IsReduced (CAt σ) := inferInstanceAs (_root_.IsReduced ℂ)
  have h₁ := (GlobalTheory.T.etaProductRule_value_eq_productForm_of_testRing E H Dw l Xo c R hR J n cf xs f hf (CAt σ) y (hA _ y)).1
  have h₂ : EtaValAt Xo c R cf xs y (etaExpr (R ^ 4) cf xs w) :=
    ⟨CAt σ, inferInstance, inferInstance, AlgHom.id c.F _, y, ev, w,
      RingHom.FaithfullyFlat.of_bijective Function.bijective_id, GlobalTheory.FramedBaseChange.refl y, hev, hw, rfl⟩
  exact ((GlobalTheory.EtaForm.etaValAt_existsUnique_natural GlobalTheory.firstFiveLaws.1 E H Dw l Xo c R hR J n cf xs).1 _ y).unique h₁ h₂
end GlobalTheory.EtaAn.ArchPt
