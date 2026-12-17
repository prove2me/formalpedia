-- Prove2me | Theorems.hex_36.hex_85.Thm_P2M_GlobalTheory_FlagZ_StepDet_det_step___f66d800a209c
-- name    : P2M_GlobalTheory_FlagZ_StepDet_det_step___f66d800a209c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:45:54.511217+00:00
-- url     : https://prove2.me/theorems/368568a8-9739-566f-a9cf-474c51dd46e5
-- title:
--   P2 M Global Theory Flag Z Step Det det step   f66d800a209c: P2 M Global Theory Flag Z Step Det det step   f66d800a209c
-- statement:
--   The P2 M Global Theory Flag Z Step Det det step   f66d800a209c construction uses the P2 M Global Theory Flag Z Step Det det step   f66d800a209c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalFlagDetIsometric.lean#L99-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalFlagDetIsometric.lean#L99-L113

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometric
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_76.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionCellFlAlt
import Definitions.hex_86.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinorCellMatRowsW
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_91.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalFlagDetIsometric
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_0f.hex_63.Thm_GlobalTheory_QCoh_pullbackSections_res
import Theorems.hex_7e.hex_c0.Thm_GlobalTheory_QCoh_pullbackSections_smul
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5a.hex_24.Thm_GlobalTheory_TripleGlue_DensePart_restrict
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.StepDet
open GlobalTheory.FlagZ.TautCell
open GlobalTheory.QCoh (pullbackSections res_pullbackSections pullbackSections_res pullback_map_app_pullbackSections
  pullbackSections_smul)
open GlobalTheory.Twist (resM resM_resM app_resM resM_self resM_smul)
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem P2M_GlobalTheory_FlagZ_StepDet_det_step___f66d800a209c (fl : ∀ _ : ι, Vert.Flag ((Scheme.Modules.pullback (flStr ι N)).obj (Taut.stdE N)) N)
    (a : ι) (l : Fin (N + 1)) (w : ι → Equiv.Perm (Fin N)) (e : Fin l → Γ((fl a).F l, cellU w)) (he : VB.IsFrame e)
    (hP : ∀ j, ((fl a).ι l).app (cellU w) (e j) = colP w a (Fin.castLE l.is_le j))
    (σ : ℤ →+* ℂ) (y : CxPts (flStr ι N) σ) (hy : y ∈ CxPts.ptsIn (flStr ι N) σ (cellU w)) :
    ((VMetric.det (((HermVB.std (𝟙 (Sp ℤ)) N).cInf.pull (flStr ι N) (Category.comp_id _)).restrict
      ((fl a).isSubbundle l) ((fl a).isVB l))).φ σ).φ ⟨_, e, he⟩ y = -Real.log (volSq (matAt w a y) l) := by sorry

alias «GlobalTheory».«FlagZ».«StepDet».«det_step_φ» := P2M_GlobalTheory_FlagZ_StepDet_det_step___f66d800a209c
