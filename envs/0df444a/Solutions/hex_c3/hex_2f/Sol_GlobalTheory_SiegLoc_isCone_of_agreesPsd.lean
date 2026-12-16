-- Prove2me | solution 1 for GlobalTheory.SiegLoc.isCone_of_agreesPsd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:39:26.889808+00:00
-- url     : https://prove2.me/submissions/e7ae02cd-2326-4ad8-b9a9-d613e2c29ea5

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFan
import Definitions.hex_66.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfCoordinateSquaresStatement
import Definitions.hex_a8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyBoundaryDivisorStatement
import Definitions.hex_06.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyRefinedFanPullback
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_e1.hex_b7.Thm_GlobalTheory_PolFan_OffDom_isCone_of_agree
import Theorems.hex_22.hex_8d.Thm_GlobalTheory_PolFan_TameZ_isCone_of_agree
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
open GlobalTheory GlobalTheory.SiegLoc
namespace GlobalTheory.SiegLoc
theorem _root_.solution (g : ℕ) (φ φs : InvFun ℤ) (X : Type) [AddCommGroup X] [Module.Finite ℤ X]
    [Module.Free ℤ X] (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (hX : Module.finrank ℤ X ≤ g)
    (hA : AgreesPsd g φs φ) (hc : IsCone id φ γ) : IsCone id φs γ :=
  TameZ.isCone_of_agree (fun B hB => (hA X hX B hB).symm) hc
end GlobalTheory.SiegLoc
