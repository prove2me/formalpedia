-- Prove2me | solution 1 for GlobalTheory.GenBasis.eq_of_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:42:32.642476+00:00
-- url     : https://prove2.me/submissions/6794512a-a522-41ca-8726-0a990dfca4a6

import Mathlib
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_43.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ScalCompSpecMap
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalBasisAlong
import Definitions.hex_5e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionIndependentSections
import Theorems.hex_d5.hex_95.Thm_GlobalTheory_GenBasis_fromGen_fst
import Theorems.hex_7a.hex_ed.Thm_GlobalTheory_GenBasis_toGen_fromGen
import Theorems.hex_38.hex_2f.Thm_P2M_GlobalTheory_GenBasis___inv_hom_dfe35b251552
import Theorems.hex_ee.hex_ee.Thm_GlobalTheory_GenBasis_sval_comb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_b2.hex_2a.Thm_GlobalTheory_UT_PullExp_sval_comb
import Theorems.hex_f4.hex_f3.Thm_GlobalTheory_UU_ExpLin_sval_comb
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_VVRank_sval_pullTo
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.FieldBaseChange
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GenBasis
variable {R : Type} [CommRing R] [IsDomain R] (G : Over (Sp R))
variable {I : Ideal R} {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} [GrpObj G]
  [IsCommMonObj G] (U : Unif I D A G) {N n : ℕ} (σ : Fin n → H0 U.LG.L N)
namespace GlobalTheory.GenBasis
theorem _root_.solution (s : LB.Sec (LPow G U.LG.L (N : ℤ) (baseK R))) (c : Fin n → Γ(Sp (FractionRing R), ⊤))
    (h : Lin G U.LG.L N (toBase (algebraMap R (FractionRing R))) (fun i => upSec G (σ i)) c s) :
    toK G U s = ∑ i, (Scheme.ΓSpecIso (CommRingCat.of (FractionRing R))).hom.hom (c i) •
      resK U.toUnifPre N (σ i) := by
  set t : SecKM U.toUnifPre N := ∑ i, (Scheme.ΓSpecIso (CommRingCat.of (FractionRing R))).hom.hom (c i) •
      resK U.toUnifPre N (σ i) with ht
  have hs : s = VVRank.pullTo (φ := fun _ : Fin 1 => pullback.fst G.hom (jK R)) (ε := fun _ => (N : ℤ))
      t (fromGen G) (fun _ => fromGen_fst G) := by
    refine sec_ext' U.LG.isLB fun y J hJ => (h y J hJ).trans ?_
    refine Eq.trans ?_ (VVRank.sval_pullTo _ _ _ (𝟙 _) y hJ).symm
    refine Eq.trans ?_ (sval_comb G U σ _ _ (Category.id_comp _) hJ).symm
    exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (congrArg _ (Γ_inv_hom _ (c i)).symm)
  subst hs
  refine sec_ext' U.LG.isLB fun x J hJ => ?_
  refine (VVRank.sval_pullTo _ (toGen G) _ (𝟙 _) x hJ).trans ((VVRank.sval_pullTo _ (fromGen G) _ _ x hJ).trans ?_)
  exact congrArg (fun r => sval t r x J) (by rw [Category.id_comp, toGen_fromGen])
end GlobalTheory.GenBasis
