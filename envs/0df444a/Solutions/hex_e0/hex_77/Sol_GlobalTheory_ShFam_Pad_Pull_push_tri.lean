-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.Pull.push_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:30:23.194677+00:00
-- url     : https://prove2.me/submissions/eb55a05e-d13a-448a-9201-01a68af53c58

import Mathlib
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrNormPush
import Definitions.hex_f6.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameComposeRingHomBaseChangeStatement
import Definitions.hex_f8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransitionUniqueAndPointsStatement
import Definitions.hex_bd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitSectionOfLocalValuesStatement
import Definitions.hex_f5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTangentOfUniqueIntegralLiftStatement
import Definitions.hex_14.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentFamilyOfUniqueLiftPrimeStatement
import Definitions.hex_a5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUniqueStatement
import Definitions.hex_d1.hex_d7.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DominatesLiftUnique
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Theorems.hex_ff.hex_12.Thm_GlobalTheory_ShFam_Pad_Pull_frame_ind
import Theorems.hex_75.hex_af.Thm_GlobalTheory_ShFam_Pad_Pull_comb_push
import Theorems.hex_52.hex_70.Thm_GlobalTheory_ShFam_Pad_Pull_chart_frame
import Theorems.hex_de.hex_26.Thm_GlobalTheory_ShFam_Pad_Pull_range_opn
import Theorems.hex_79.hex_16.Thm_GlobalTheory_ShFam_Pad_Pull_exists_open_lift
import Theorems.hex_21.hex_53.Thm_GlobalTheory_ShFam_Pad_Pull_tri_of_sameFlag
import Theorems.hex_0c.hex_d6.Thm_GlobalTheory_ShFam_Pad_Pull_chart_tri
import Theorems.hex_e7.hex_c1.Thm_P2M_GlobalTheory_ShFam_Pad_Pull_map___7433904b1fcd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_66.hex_0e.Thm_GlobalTheory_T_transition_unique_and_points
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_00.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_Chart_comb_push
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv actR)
open GlobalTheory.LieMet MonObj
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Pull
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
variable {Z Z' : Mdl Y i₀} {f : Z'.X ⟶ Z.X} (hf : IsMap Z' Z f) {τ : (Y Z'.i).X ⟶ (Y Z.i).X}
  {mu : SABMap (Y Z'.i).t (Y Z.i).t τ} (hT : IsTrans Z.i Z'.i τ mu)
include hf hT
namespace GlobalTheory.ShFam.Pad.Pull
theorem _root_.solution (hty : ∀ τ n, n ≤ Dw.mult τ → n ∈ Z.ty τ) {k : Type} [Field k] {a : Fin Z.m} {a' : Fin Z'.m}
    {φ : Γ(Z.X, (Z.U a).1) →+* k} {φ' : Γ(Z'.X, (Z'.U a').1) →+* k} {w : Sp k ⟶ Z'.X}
    (h' : spMap φ' ≫ Z'.chart a' = w) (h : spMap φ ≫ Z.chart a = w ≫ f) (σ : E →+* ℂ) :
    Tri (Y Z.i).t ((w ≫ f) ≫ Z.π) ((Z.fr a).bc φ σ) fun i => (Z'.fr a').bc φ' σ i ≫ mu.φ := by
  have hty' : ∀ τ n, n ≤ Dw.mult τ → n ∈ Z'.ty τ := fun τ n hn => hf.1.2.2 τ (hty τ n hn)
  obtain ⟨τ', mu', u, h1, -, ⟨a₁', φ₁', k1', F', S'⟩, a₁, φ₁, k1, F, S⟩ := hf.2 k w (range_opn Z' h')
  obtain ⟨y, hy⟩ := exists_open_lift Z' h'
  have e : (fun σ i => u σ i ≫ mu'.φ) = fun σ i => u σ i ≫ mu.φ := funext fun σ => funext fun i =>
    (GlobalTheory.T.transition_unique_and_points E H Dw Xo p W Y _ _ _ _ _ _ hf.1.2.1 h1 hT).2 k y _ _ _ ((F'.1 σ i).1.1.trans (by rw [hy]))
  rw [e] at F S
  have t1 := ((tri_of_sameFlag hty' S' σ).symm (frame_ind (chart_frame Z' k1') σ) (frame_ind F' σ)).1.trans
    (frame_ind F' σ).1 (frame_ind (chart_frame Z' k1') σ).1 (chart_tri Z' hty' k1' h' σ)
  refine ((chart_tri Z hty h k1 σ).trans (frame_ind (chart_frame Z h) σ).1 (frame_ind (chart_frame Z k1) σ).1
    (tri_of_sameFlag hty S σ)).trans (frame_ind (chart_frame Z h) σ).1 (frame_ind F σ).1 fun j => ?_
  obtain ⟨cf, c1, c2⟩ := t1 j
  exact ⟨cf, c1, (comb_push mu (by rw [Category.assoc, Category.assoc, map_π hf hT]) (frame_ind F' σ).1
    ((frame_ind (chart_frame Z' h') σ).1 j) cf).2 c2⟩
end GlobalTheory.ShFam.Pad.Pull
