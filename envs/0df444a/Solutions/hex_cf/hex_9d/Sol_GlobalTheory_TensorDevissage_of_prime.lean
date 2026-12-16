-- Prove2me | solution 1 for GlobalTheory.TensorDevissage.of_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:32:09.410836+00:00
-- url     : https://prove2.me/submissions/fc71b32d-1d1c-4980-b2a5-a6fd1725a6ad

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_af.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRationalInjectivity
import Theorems.hex_c5.hex_bf.Thm_GlobalTheory_TensorDevissage_of_subsingleton
import Theorems.hex_1f.hex_2a.Thm_GlobalTheory_TensorDevissage_of_injective
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_TensorDevissage_subsingleton_of_surj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_FiniteCoh_of_subsingleton
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_7f.hex_5b.Thm_GlobalTheory_FrameCmp_Ind_of_injective
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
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
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.TensorDevissage
variable {A : Type} [CommRing A] {I : Type} {B : I → Type} [∀ i, CommRing (B i)]
variable (φ : ∀ i, A →+* B i)
namespace GlobalTheory.TensorDevissage
theorem _root_.solution [Module.Flat ℤ A] (p : ℕ) (hp : p.Prime) (hP : JointInj φ (ZMod p)) {C : Type}
    [AddCommGroup C] (t : ℤ →ₗ[ℤ] C) (ht : Function.Surjective t) (htp : t p = 0) :
    JointInj φ C := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  by_cases htop : LinearMap.ker t = ⊤
  · haveI := subsingleton_of_surj t ht fun n => by
      rw [LinearMap.ker_eq_top.mp htop]; rfl
    exact of_subsingleton φ C
  · have hk : LinearMap.ker t = Ideal.span {(p : ℤ)} := by
      refine (hmax.eq_of_le htop ?_).symm
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact LinearMap.mem_ker.mpr htp
    let e : C ≃+ ZMod p := ((t.quotKerEquivOfSurjective ht).symm.toAddEquiv.trans
      (Submodule.quotEquivOfEq _ _ hk).toAddEquiv).trans (Int.quotientSpanNatEquivZMod p).toAddEquiv
    exact of_injective φ e.toAddMonoidHom.toIntLinearMap e.injective hP
end GlobalTheory.TensorDevissage
