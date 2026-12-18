-- Prove2me | solution 1 for GlobalTheory.FrobFilt.isFrob_cokernel_powHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:34:11.297257+00:00
-- url     : https://prove2.me/submissions/7cf98ce3-0475-4bb8-a3e4-0ce0417577e4

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_e9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoFlagLiftExists
import Definitions.hex_27.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExists
import Theorems.hex_19.hex_99.Thm_GlobalTheory_FrobPow_powHom_comp
import Theorems.hex_fa.hex_33.Thm_GlobalTheory_FrobPow_nonempty_pullback_cokernel_pow
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_77.hex_d1.Thm_GlobalTheory_MixedLocalChains_FrobQuot_isIso_unit_fibI
import Theorems.hex_25.hex_0a.Thm_GlobalTheory_MixedLocalChains_FrobQuot_natCast_eq_zero_fibI
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_2a.hex_71.Thm_GlobalTheory_SS_FrobField_absFrob_appLE
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LB
open GlobalTheory GlobalTheory.FrobFilt
open GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobPow
namespace GlobalTheory.FrobFilt
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (p : ℕ) [Fact p.Prime] {B : GlobalTheory.Vert.Model O} {L M : LB B.X} (hL : L.IsLB) (hM : M.IsLB)
    (ψ : toMod L ⟶ toMod M) (φ : toMod M ⟶ toMod L) {g : Γ(B.X, ⊤)} (hg : IsRootOfP p g p)
    (h : φ ≫ ψ = smulHom _ g) : IsFrob p (cokernel ψ) (cokernel (powHom p hL ψ)) := by
  have hp := FrobQuot.natCast_eq_zero_fibI p B
  refine ⟨hp, ?_⟩
  have hC : smulHom (cokernel (powHom p hL ψ)) (g ^ p) = 0 :=
    (cancel_epi (cokernel.π _)).1 (by
      rw [comp_zero, ← smulHom_comp, ← powHom_comp p hM hL φ ψ g h, Category.assoc,
        cokernel.condition, comp_zero])
  have hCp : smulHom (cokernel (powHom p hL ψ)) (p : Γ(B.X, ⊤)) = 0 := by
    obtain ⟨u, hu⟩ := hg
    have e : (p : Γ(B.X, ⊤)) = (u⁻¹).val * g ^ p := by rw [hu, Units.inv_mul_cancel_left]
    rw [e, smulHom_mul, hC, zero_comp]
  haveI := isQuasicoherent_toMod (isLB_pwN p hL)
  haveI := isQuasicoherent_toMod (isLB_pwN p hM)
  have hI := FrobQuot.isIso_unit_fibI p B (cokernel (powHom p hL ψ)) hCp
  obtain ⟨e₃⟩ := nonempty_pullback_cokernel_pow p
    (π := GlobalTheory.SS.FrobField.absFrob _ p 1 Fact.out hp ≫ (fibI p B).subschemeι)
    (ι := (fibI p B).subschemeι) (fun _ => rfl) (fun U W e e' a => by
      rw [← Scheme.Hom.appLE_comp_appLE (GlobalTheory.SS.FrobField.absFrob _ p 1 Fact.out hp)
        (fibI p B).subschemeι U W W e' le_rfl, CommRingCat.hom_comp, RingHom.comp_apply]
      exact (GlobalTheory.SS.FrobField.absFrob_appLE _ p 1 Fact.out hp W le_rfl _).trans (by rw [pow_one]))
    hL hM ψ
  have e₄ := @asIso _ _ _ _ ((Scheme.Modules.pullbackPushforwardAdjunction
    (fibI p B).subschemeι).unit.app (cokernel (powHom p hL ψ))) hI
  exact ⟨e₄ ≪≫ (Scheme.Modules.pushforward (fibI p B).subschemeι).mapIso e₃⟩
end GlobalTheory.FrobFilt
