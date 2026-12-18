-- Prove2me | solution 1 for GlobalTheory.ChainPts.Cover.isQuasicoherent_coker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T11:44:02.600887+00:00
-- url     : https://prove2.me/submissions/b7e50294-a8bb-491f-ab82-15bd5ff4201d

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_b1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
import Definitions.hex_40.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelRootsOfUnityStatement
import Definitions.hex_56.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainExistsStatement
import Definitions.hex_9a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainMapStatement
import Definitions.hex_ec.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SystemCoverOfChainsStatement
import Definitions.hex_d7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsNormalModelVectorBundleStatement
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPullbackStatement
import Definitions.hex_e0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelFramesBaseChangeStatement
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechainPullbackStatement
import Definitions.hex_e3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelKernelVectorBundleStatement
import Definitions.hex_40.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelVectorBundleOfPresentationStatement
import Definitions.hex_53.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharPStatement
import Definitions.hex_86.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharPDualStatement
import Definitions.hex_52.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainCoverOfHyp
import Theorems.hex_d0.hex_cf.Thm_GlobalTheory_AbLaw_lbSheaf_isQuasicoherent
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.Cover
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime] [CharZero O]
  [CharP (ResidueField O) p] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
variable {o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} (P : PreChain p o Lie Om π)
namespace GlobalTheory.ChainPts.Cover
theorem _root_.solution {r : ℕ} (vb : GlobalTheory.VB.IsVB Lie.V r) : (cokernel P.j).V.IsQuasicoherent := by
  haveI := vb.isQuasicoherent
  haveI := (P.q 0).vb.isQuasicoherent
  haveI := (P.q 0).vb'.isQuasicoherent
  haveI : (P.q 0).mod.V.IsQuasicoherent := isQuasicoherent_of_iso (Examples₂.cokV (P.q 0).ψ).symm
  exact isQuasicoherent_of_iso (Examples₂.cokV P.j).symm
end GlobalTheory.ChainPts.Cover
