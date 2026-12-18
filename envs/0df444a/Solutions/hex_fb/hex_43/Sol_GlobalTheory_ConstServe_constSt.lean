-- Prove2me | solution 1 for GlobalTheory.ConstServe.constSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T04:30:42.99508+00:00
-- url     : https://prove2.me/submissions/6d34f2d5-62b2-4e04-b05a-59e5b434937e

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_e7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerRegularizedPotentialBoundStatement
import Definitions.hex_e4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFormIsClosedStatement
import Definitions.hex_57.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffBoundaryComplementVolumeZeroStatement
import Definitions.hex_f4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFormPlurisubharmonicPotentialStatement
import Definitions.hex_fd.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelBoundGivesConstantBound
import Theorems.hex_fd.hex_ad.Thm_GlobalTheory_ConstServe_exists_commonConst
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1a.hex_71.Thm_GlobalTheory_AbelianExp_HolOn_const
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_1f.hex_69.Thm_GlobalTheory_BddArc_AbsSumAt_const
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a1.hex_da.Thm_GlobalTheory_GradedCompare_Cmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c9.hex_bc.Thm_GlobalTheory_Published_IsFormPsh_const
import Theorems.hex_05.hex_ad.Thm_GlobalTheory_RelExp_HolAt_const
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_T_kaehler_regularized_potential_bound
import Theorems.hex_ec.hex_fa.Thm_GlobalTheory_T_off_boundary_complement_volume_zero
import Theorems.hex_d6.hex_2c.Thm_GlobalTheory_T_theta_form_is_closed
import Theorems.hex_1d.hex_44.Thm_GlobalTheory_T_theta_form_plurisubharmonic_potential
import Theorems.hex_d2.hex_60.Thm_GlobalTheory_ThetaCompare_Reg_const
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_4c.hex_b6.Thm_GlobalTheory_ZH_FrameNorm_Reg_const
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry CategoryTheory MeasureTheory Set GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.CxPts GlobalTheory.TrueGeo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ProjVar Formalism.L2.Pj Formalism.L2.Geo
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstServe
namespace GlobalTheory.ConstServe
theorem _root_.solution (hP2 : Hypotheses2) (hPH : HypothesesH) (hD : GlobalTheory.Published.DemaillyRegularisation) (hK : KernelSt) : ConstSt := by
  intro D O x P hc hf hr
  refine P.const (exists_commonConst _ _ _ _ (fun k σ => P.om_kaehler k σ) fun k σ τ i hi => ?_)
  obtain ⟨v, hv, hvψ⟩ := GlobalTheory.T.theta_form_plurisubharmonic_potential hP2 hPH D O x P hc hf hr k σ τ i hi
  obtain ⟨A, K, δ, hreg, -⟩ := hD _ _ _ σ _ inferInstance inferInstance (P.om k σ) (thW (refMet x O.Φ) k σ (fund τ i))
    (P.exph k σ) v (P.om_kaehler k σ) (P.exph_is k σ) (GlobalTheory.T.theta_form_is_closed D O x P hc hf hr k σ _) hv
  obtain ⟨δ', h'⟩ := GlobalTheory.T.kaehler_regularized_potential_bound hK _ _ _ σ _ inferInstance (P.om k σ) _ (P.exph k σ)
    (phW (metsOf x O.Φ) (refMet x O.Φ) k σ (fund τ i)) (fun y => (v y).toReal) (offBd O.Φ k σ)ᶜ
    (P.om_kaehler k σ) (P.exph_is k σ) (fun y hy => (hvψ y (not_not.1 hy)).symm) (GlobalTheory.T.off_boundary_complement_volume_zero D O x P hc hf hr k σ) A K δ hreg
  exact ⟨A, K, δ', h'⟩
end GlobalTheory.ConstServe
