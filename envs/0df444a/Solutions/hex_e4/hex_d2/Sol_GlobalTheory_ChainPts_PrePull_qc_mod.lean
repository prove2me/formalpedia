-- Prove2me | solution 1 for GlobalTheory.ChainPts.PrePull.qc_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:44:57.348313+00:00
-- url     : https://prove2.me/submissions/ea7bf46c-2490-4f09-b8e8-330d53d20871

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_05.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLiftPullback
import Definitions.hex_e5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSubschemeCounitIso
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_cc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariant
import Definitions.hex_3a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechainPullback
import Theorems.hex_d0.hex_cf.Thm_GlobalTheory_AbLaw_lbSheaf_isQuasicoherent
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.PrePull
local notation "pb" => Scheme.Modules.pullback
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime]
  {B B' : Vert.Model O} (g : Vert.Model.Hom B' B) {Λ : Type} [CommRing Λ]
namespace GlobalTheory.ChainPts.PrePull
theorem _root_.solution (P : EPres B Λ) : P.mod.V.IsQuasicoherent := by
  have := P.vb.isQuasicoherent
  have := P.vb'.isQuasicoherent
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso (Examples₂.cokV P.ψ).symm
    (inferInstanceAs (cokernel P.ψ.hom).IsQuasicoherent)
end GlobalTheory.ChainPts.PrePull
