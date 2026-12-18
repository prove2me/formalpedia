-- Prove2me | solution 1 for GlobalTheory.ChainParts.chainPtsSt_of_eqChainSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:43:07.371546+00:00
-- url     : https://prove2.me/submissions/6f745ea1-9ac7-4ead-9b42-e2a672545208

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_e8.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactFunctorEquivariantChainStatement
import Definitions.hex_c3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingDualBasisExistsStatement
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentDecompositionDualBasisStatement
import Definitions.hex_c3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentProjectionFunctorLinearExactStatement
import Definitions.hex_a7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentProjectionVectorBundleRankStatement
import Definitions.hex_0d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFrobeniusLiftCompatStatement
import Definitions.hex_7f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootOfPDivisibilityNormalModelStatement
import Definitions.hex_23.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalModelBasisEmbeddingDecompStatement
import Definitions.hex_d6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalModelEmbeddingDecompUniqueStatement
import Definitions.hex_0c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPointsOfEqualChains
import Theorems.hex_fc.hex_24.Thm_GlobalTheory_ChainParts_exists_chain_parts
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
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
import Theorems.hex_be.hex_13.Thm_GlobalTheory_T_unramified_embedding_dual_basis_exists
import Theorems.hex_a7.hex_90.Thm_GlobalTheory_T_vertical_model_basis_embedding_decomp
import Theorems.hex_b4.hex_7d.Thm_GlobalTheory_T_vertical_model_embedding_decomp_unique
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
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
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
open scoped Classical
open GlobalTheory GlobalTheory.ChainParts
set_option maxHeartbeats 800000
namespace GlobalTheory.ChainParts
theorem _root_.solution : EqChainSt → ChainPtsSt := fun hE D O hO p _ _ hun _ W hW jc hjc z o c =>
  haveI := isDiscreteValuationRing_V z.Z.i.c (Fact.out : p.Prime) hW
  haveI := charP_residueField_of_mem_nonunits z.Z.i.c (Fact.out : p.Prime) hW
  (GlobalTheory.T.unramified_embedding_dual_basis_exists z jc hjc hun).elim fun n h => h.elim fun b h => h.elim fun ev h => h.elim fun cf h =>
  (hE D O hO p W hW jc hjc z o c).elim fun B k => k.elim fun f k => k.elim fun Q k =>
  haveI := h.1
  (exists_chain_parts p k.1 Q (phiPow D 1) b ev cf h.2.2.2.2.1 h.2.1 h.2.2.2.2.2).elim fun Ch hCh =>
  ⟨B, f, Ch, k.1, k.2.1, fun τ =>
    ⟨(hCh τ).1.elim fun r e => e.elim fun vb e => e.elim fun vb' e => e.elim fun iso e =>
      e.symm ▸ GlobalTheory.T.vertical_model_basis_embedding_decomp z jc c B f n b ev cf h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 Q.lw k.2.2.1 τ r vb vb' iso,
     (hCh τ).2.elim fun r e => e.elim fun vb e => e.elim fun vb' e => e.elim fun iso e =>
      e.symm ▸ GlobalTheory.T.vertical_model_embedding_decomp_unique z jc c B f n b ev cf h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 Q.oo k.2.2.2 τ r vb vb' iso⟩⟩
end GlobalTheory.ChainParts
