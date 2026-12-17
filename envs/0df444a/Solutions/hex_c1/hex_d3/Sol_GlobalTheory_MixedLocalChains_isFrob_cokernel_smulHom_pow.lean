-- Prove2me | solution 1 for GlobalTheory.MixedLocalChains.isFrob_cokernel_smulHom_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:14.947394+00:00
-- url     : https://prove2.me/submissions/7580446e-946f-4e96-80ba-b3ccd20af0eb

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Theorems.hex_8f.hex_ca.Thm_GlobalTheory_MixedLocalChains_FrobQuot_nonempty_pullback_cokernel
import Theorems.hex_25.hex_0a.Thm_GlobalTheory_MixedLocalChains_FrobQuot_natCast_eq_zero_fibI
import Theorems.hex_77.hex_d1.Thm_GlobalTheory_MixedLocalChains_FrobQuot_isIso_unit_fibI
import Theorems.hex_41.hex_5c.Thm_GlobalTheory_MixedLocalChains_FrobQuot_appTop_absFrob_comp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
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
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains
noncomputable section
open GlobalTheory GlobalTheory.MixedLocalChains
open GlobalTheory.MixedLocalChains.FrobQuot
namespace GlobalTheory.MixedLocalChains
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ)
    [Fact p.Prime] (B : GlobalTheory.Vert.Model O) (f : Γ(B.X, ⊤)), f ^ p ∣ (p : Γ(B.X, ⊤)) →
    IsFrob p (cokernel (GlobalTheory.smulHom (GlobalTheory.QCoh.structureModule B.X) f))
      (cokernel (GlobalTheory.smulHom (GlobalTheory.QCoh.structureModule B.X) (f ^ p))) := by
  intro O _ _ _ p _ B f hf
  have hp := natCast_eq_zero_fibI p B
  refine ⟨hp, ?_⟩
  have hC : smulHom (cokernel (smulHom (QCoh.structureModule B.X) (f ^ p))) (f ^ p) = 0 :=
    (cancel_epi (cokernel.π _)).1 (by rw [comp_zero, ← smulHom_comp, cokernel.condition])
  have hCp : smulHom (cokernel (smulHom (QCoh.structureModule B.X) (f ^ p))) (p : Γ(B.X, ⊤)) = 0 := by
    obtain ⟨c, hc⟩ := hf
    rw [hc, smulHom_mul, hC, comp_zero]
  have hI := isIso_unit_fibI p B (cokernel (smulHom (QCoh.structureModule B.X) (f ^ p))) hCp
  obtain ⟨e₁⟩ := nonempty_pullback_cokernel (GlobalTheory.SS.FrobField.absFrob _ p 1 Fact.out hp ≫ (fibI p B).subschemeι)
    f (((fibI p B).subschemeι.appTop f) ^ p) (appTop_absFrob_comp p B hp f)
  obtain ⟨e₂⟩ := nonempty_pullback_cokernel (fibI p B).subschemeι (f ^ p) (((fibI p B).subschemeι.appTop f) ^ p)
    (map_pow _ _ _)
  have e₃ : (Scheme.Modules.pullback (fibI p B).subschemeι).obj
      (cokernel (smulHom (QCoh.structureModule B.X) (f ^ p))) ≅
      (Scheme.Modules.pullback (GlobalTheory.SS.FrobField.absFrob _ p 1 Fact.out hp ≫ (fibI p B).subschemeι)).obj
        (cokernel (smulHom (QCoh.structureModule B.X) f)) := e₂ ≪≫ e₁.symm
  have e₄ := @asIso _ _ _ _ ((Scheme.Modules.pullbackPushforwardAdjunction (fibI p B).subschemeι).unit.app
      (cokernel (smulHom (QCoh.structureModule B.X) (f ^ p)))) hI
  exact ⟨e₄ ≪≫ (Scheme.Modules.pushforward (fibI p B).subschemeι).mapIso e₃⟩
end GlobalTheory.MixedLocalChains
