-- Prove2me | Theorems.hex_1d.hex_eb.Thm_GlobalTheory_AmpleGen_cls_mix_pull
-- name    : GlobalTheory.AmpleGen.cls_mix_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:32:28.338374+00:00
-- url     : https://prove2.me/theorems/1deb8d9b-06fa-56f1-ac23-14086c0c75eb
-- title:
--   Ample Gen: cls mix pull
-- statement:
--   The Ample Gen construction uses the cls mix pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechNonvanishingInvMixPairKunnethIsogeny.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechNonvanishingInvMixPairKunnethIsogeny.lean#L36-L44

import Mathlib
import Definitions.hex_f2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiMapFst
import Definitions.hex_cc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietySquareLinearEndomorphismFiniteLocaStatement
import Definitions.hex_e4.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardPullbackZpowEqMumfordFormulaStatement
import Definitions.hex_45.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardPullbackZpowMulMixedSplitStatement
import Definitions.hex_ac.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankCechLBHomologyExtProd
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_fb.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechComplexAcyclicAdditiveLineBundleNoSections
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinFreeAwayOfFinitePresentation
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVariety
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_b0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechNonvanishingInvMixPairKunnethIsogeny
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_79.hex_05.Thm_GlobalTheory_MulLawsCompare_DualRefines_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_dd.hex_81.Thm_GlobalTheory_SharpAdjoint_isLB_linComb
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleGen
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleGen
open GlobalTheory.CechPic

theorem GlobalTheory.AmpleGen.cls_mix_pull {K : Type} [Field K] (A : Over (Sp K)) [GrpObj A] {L : LB A.left} (hL : L.IsLB)
    {T : Over (Sp K)} (z : T ⟶ A) (a b : ℤ) :
    cls ((mix A L a b).pull z.left) (LB.isLB_pull (LB.isLB_linComb hL _ _) _) =
      a • pull z.left (cls L hL) + b • pull (z⁻¹).left (cls L hL) := by sorry
