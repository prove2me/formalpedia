-- Prove2me | solution 1 for GlobalTheory.RealMult.ChartFun.isRapoport_of_field_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:19:11.836324+00:00
-- url     : https://prove2.me/submissions/099ce9b9-9043-4d43-a44b-5f1dd47a4965

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_9d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPModel
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_e6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RTensorEqZeroOfRestrictAffineInf
import Definitions.hex_49.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleUnitObjOfCovers
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefSpecMap
import Definitions.hex_f2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSectionOfCoefficientSpec
import Definitions.hex_4c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAffineOpenUnits
import Definitions.hex_76.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleOfFaithfullyFlatStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeTensorModuleCompatStatement
import Definitions.hex_16.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChartFunOfRestrictsToVal
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_4c.hex_aa.Thm_GlobalTheory_RealMult_Obj_exists_lieEquiv
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_63.hex_cb.Thm_GlobalTheory_T_base_change_tensor_module_compat
import Theorems.hex_75.hex_87.Thm_GlobalTheory_T_invertible_of_faithfully_flat
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.ChartFun
open GlobalTheory.RealMult.RuleDescend
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}
namespace GlobalTheory.RealMult.ChartFun
theorem _root_.solution {K L : Type} [Field K] [Field L] (σ : K →+* L) {X : Obj F 𝔠 (Sp K)}
    {X' : Obj F 𝔠 (Sp L)} {φ : X'.A.left ⟶ X.A.left} (h : X'.IsPullBy X (spMap σ) φ) (hX' : X'.IsRapoport) :
    X.IsRapoport := by
  letI := σ.toAlgebra
  obtain ⟨e, -, he⟩ := Obj.exists_lieEquiv (R' := L) h
  letI := X.lieModule
  letI := X'.lieModule
  obtain ⟨_, hff, ⟨Φ⟩⟩ := GlobalTheory.T.base_change_tensor_module_compat K L (𝓞 F) X.Lie X'.Lie e he
  haveI : Module.Invertible (L ⊗[ℤ] 𝓞 F) X'.Lie := hX'
  haveI : IsNoetherianRing (K ⊗[ℤ] 𝓞 F) := Algebra.FiniteType.isNoetherianRing K _
  exact GlobalTheory.T.invertible_of_faithfully_flat (K ⊗[ℤ] 𝓞 F) (L ⊗[ℤ] 𝓞 F) X.Lie (Module.Invertible.congr Φ.symm)
end GlobalTheory.RealMult.ChartFun
