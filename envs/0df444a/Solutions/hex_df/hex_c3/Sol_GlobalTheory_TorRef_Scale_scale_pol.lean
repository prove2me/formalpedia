-- Prove2me | solution 1 for GlobalTheory.TorRef.Scale.scale_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:53:00.581377+00:00
-- url     : https://prove2.me/submissions/71079fe2-2cc6-4986-9ab4-b9eff9ed8aed

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_06.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationScaledMultiple
import Theorems.hex_b2.hex_64.Thm_GlobalTheory_TorRef_Scale_isLB_of_chartPull
import Theorems.hex_32.hex_39.Thm_GlobalTheory_TorRef_Scale_idlAlong_nsmul
import Theorems.hex_8f.hex_c5.Thm_GlobalTheory_TorRef_Scale_evalZ_comb_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_22.hex_2b.Thm_GlobalTheory_VolBasic_Eff_nsmul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_d0.hex_95.Thm_GlobalTheory_isAmpleLB_basic
import Theorems.hex_23.hex_bc.Thm_GlobalTheory_isAmpleLB_congr
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_bd.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_nsmul
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.Scale
variable {X : Scheme.{0}}
namespace GlobalTheory.TorRef.Scale
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Z : Model Xo c β)
    (ψ φ : InvFun (𝓞 E)) (x y m n : ℕ) (BD : EffCartierData Z.X) : 0 < n → IsPol (comb x ψ y φ) m Z BD →
    ∃ BD' : EffCartierData Z.X, IsPol (comb (n * x) ψ (n * y) φ) (n * m) Z BD' := by
  intro hn h
  refine ⟨BD.nsmul n, ?_, ?_⟩
  · intro W _ _ _ hW ϖ hϖ χ t s P hr be hbe hmono
    obtain ⟨k, hk, hI⟩ := h.1 W hW ϖ hϖ χ t s P hr be hbe hmono
    refine ⟨k * n, ?_, ?_⟩
    · rw [evalZ_comb_mul, ← hk]
      push_cast
      ring
    · rw [idlAlong_nsmul, hI, Ideal.span_singleton_pow, pow_mul]
  · have hA : GlobalTheory.IsAmpleLB (polOf Z m BD) := h.2
    have hpow : GlobalTheory.IsAmpleLB (lbPow (polOf Z m BD) n) := (isAmpleLB_basic.2.1 hA.isLB hn).2 hA
    have hc : ⨆ p, (polOf Z (n * m) (BD.nsmul n)).U p = ⊤ := by
      apply top_unique
      intro z _
      have hz : z ∈ (⊤ : Z.X.Opens) := trivial
      rw [← hpow.isLB.cover, TopologicalSpace.Opens.mem_iSup] at hz
      obtain ⟨J, hJ⟩ := hz
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨J PUnit.unit, Set.mem_iInter.1 hJ PUnit.unit⟩
    have hQ : (polOf Z (n * m) (BD.nsmul n)).IsLB :=
      isLB_of_chartPull hpow.isLB (scaleChart (GlobalTheory.FlagMod.detOm Z) BD m n) hc
    exact (isAmpleLB_congr hQ hpow.isLB
      (CechPic.iso_of_chart hpow.isLB (scaleChart (GlobalTheory.FlagMod.detOm Z) BD m n))).2 hpow
end GlobalTheory.TorRef.Scale
