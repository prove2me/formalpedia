-- Prove2me | solution 1 for GlobalTheory.DefiniteBC.GoodModel.cuspReadG_iff_cuspReadT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:33:45.207911+00:00
-- url     : https://prove2.me/submissions/bf4100d6-4c00-4e8c-af1c-20a9cb784868

import Mathlib
import Definitions.hex_f2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DivisibleGroupTowerCompatibility
import Definitions.hex_d9.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CGTrueT
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspReadTOfCuspRead
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsLocEqOfIsLocComp
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_cd.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsComplementaryProductAbsPow_fc185338c5a132da
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspReadGIffCuspReadT
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_1a.hex_ab.Thm_GlobalTheory_CuspRep_LocEx_exists_isLocComp
import Theorems.hex_be.hex_b1.Thm_GlobalTheory_CuspRep_ParLawsT_cls_loc_eq_of_isLocComp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_8d.hex_ef.Thm_GlobalTheory_automorphicFormsFiniteGL
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.DefiniteBC GlobalTheory.RowTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DefiniteBC GlobalTheory.DefiniteBC.GoodModel
attribute [local instance] host_isCMField
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.DefiniteBC.GoodModel
theorem _root_.solution (rc : RecMap A) : CuspReadG rc ↔ GlobalTheory.RecT.CuspReadT rc := by
  refine ⟨fun h a P ha hc hg => h a P ha hc fun w σ hσ => ?_, fun h a P ha hc hg => h a P ha hc fun w => ?_⟩
  · obtain ⟨σ', hσ', hg'⟩ := hg w
    have e := (ParLawsT.cls_loc_eq_of_isLocComp hσ).symm.trans (ParLawsT.cls_loc_eq_of_isLocComp hσ')
    change UpperTheory.Zero.LLC.Good (cls (ParLaws.toRep σ))
    rw [e]; exact hg'
  · obtain ⟨σ, hσ, -⟩ := LocEx.exists_isLocComp GlobalTheory.automorphicFormsFiniteGL H.E a P w
    exact ⟨σ, hσ, hg w σ hσ⟩
end GlobalTheory.DefiniteBC.GoodModel
