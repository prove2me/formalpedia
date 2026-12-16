-- Prove2me | solution 1 for GlobalTheory.LatJet.jetLift_of_deformation_of_deRham
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:29:53.909727+00:00
-- url     : https://prove2.me/submissions/29909429-ac6b-434e-95c6-d42ae29b28cc

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_a7.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetGroupMorphismBaseChangeStatement
import Definitions.hex_ca.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismAdmissibleConnectionStatement
import Definitions.hex_19.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismDeterminantGeneratorStatement
import Definitions.hex_5a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetLiftOfDeformationDeRham
import Theorems.hex_73.hex_c9.Thm_GlobalTheory_LatJet_jetConstMor
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_T_jet_group_morphism_base_change
import Theorems.hex_5c.hex_1d.Thm_GlobalTheory_T_jet_morphism_admissible_connection
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_T_jet_morphism_determinant_generator
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.LatVal GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatJet
namespace GlobalTheory.LatJet
theorem _root_.solution (hGD : GlobalTheory.Published.GrothendieckDeformation) (hDR : GlobalTheory.Published.AbelianDeRham)
    (hDC : GlobalTheory.Published.AbelianDualCrystal) : JetLift := by
  intro F _ _ _ 𝔠 R _ _ _ _ I _ n J X δ N hN
  have m := jetConstMor J X
  obtain ⟨X', i, pull, hF⟩ := GlobalTheory.T.jet_morphism_admissible_connection hGD hDR hDC F 𝔠 R I n J X N hN m
  obtain ⟨δ', hδ⟩ := GlobalTheory.T.jet_morphism_determinant_generator hGD hDR hDC F 𝔠 R I n J X δ N hN m
    (GlobalTheory.T.jet_group_morphism_base_change hGD hDR hDC F 𝔠 R I n J X m) X' i pull hF
  exact ⟨⟨X', i, pull, m, δ', fun x hx d hd ↦ hF ▸ Submodule.subset_span ⟨x, hx, hd⟩, hδ⟩⟩
end GlobalTheory.LatJet
