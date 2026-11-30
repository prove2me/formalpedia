-- Prove2me | solution 1 for GlobalTheory.exists_sum_mul_mul_eq_matrixUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:14:45.59059+00:00
-- url     : https://prove2.me/submissions/d78fe021-91f8-40b2-9e76-82c024443410

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_0c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSumTwoSidedMulEqMatrixUnitUnitaryDatum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
open GlobalTheory
variable {F C : Type} [Field F] [Ring C] [Algebra F C] [FiniteDimensional F C]
  [Algebra.IsCentral F C] [IsSimpleRing C]
namespace GlobalTheory
theorem _root_.solution (n : ℕ) (hn : 0 < n) (hC : Module.finrank F C = n ^ 2)
    (γ : C) (hγ : (minpoly F γ).natDegree = n)
    (L : Type) [Field L] (ι : L →+* C) (hιinj : Function.Injective ι)
    (hι : ∀ z : C, z * γ = γ * z ↔ ∃ w, ι w = z) (r : ℕ) (e : Fin r → C)
    (he : ∀ x : C, ∃! c : Fin r → L, x = ∑ i, ι (c i) * e i) (i i' : Fin r) :
    ∃ (N : ℕ) (l : Fin N → L) (c : Fin N → C), ∀ β : Fin r → L,
      ∑ k, ι (l k) * (∑ i'', ι (β i'') * e i'') * c k = ι (β i') * e i := by
  classical
  let S : Subalgebra F C := Subalgebra.centralizer F {γ}
  have memS : ∀ z : C, z ∈ S ↔ ∃ w, ι w = z := by
    intro z
    rw [← hι z]
    simp [S, Subalgebra.mem_centralizer_iff, eq_comm]
  have hιS : ∀ w, ι w ∈ S := fun w => (memS _).2 ⟨w, rfl⟩
  have hγS : γ ∈ S := (memS γ).2 ((hι γ).1 rfl)
  have hcomm : ∀ s t : C, s ∈ S → t ∈ S → s * t = t * s := by
    intro s t hs ht
    obtain ⟨a, rfl⟩ := (memS s).1 hs
    obtain ⟨b, rfl⟩ := (memS t).1 ht
    rw [← map_mul, ← map_mul, mul_comm]
  let j : L →+* S :=
    { toFun := fun w => ⟨ι w, hιS w⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  have hj : Function.Bijective j := by
    refine ⟨fun a b h => hιinj (congrArg Subtype.val h), fun s => ?_⟩
    obtain ⟨w, hw⟩ := (memS s).1 s.2
    exact ⟨w, Subtype.ext hw⟩
  haveI : IsSimpleRing S := IsSimpleRing.of_ringEquiv (RingEquiv.ofBijective j hj) inferInstance
  let Φ : S ⊗[F] Cᵐᵒᵖ →ₐ[F] Module.End F C :=
    (AlgHom.mulLeftRight F C).comp (Algebra.TensorProduct.map S.val (AlgHom.id F Cᵐᵒᵖ))
  have hΦ : ∀ (s : S) (b : Cᵐᵒᵖ) (x : C), Φ (s ⊗ₜ b) x = (s : C) * x * b.unop := by
    intro s b x
    simp [Φ, AlgHom.mulLeftRight_apply]
  have hΦinj : Function.Injective Φ :=
    (IsSimpleRing.injective_ringHom_or_subsingleton_codomain Φ.toRingHom).resolve_right
      (not_subsingleton _)

  have hWl : ∀ t : S ⊗[F] Cᵐᵒᵖ, ∀ (s : S) (x : C), Φ t ((s : C) * x) = (s : C) * Φ t x := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => intro s x; simp
    | tmul a b =>
      intro s x
      rw [hΦ, hΦ, ← mul_assoc, hcomm _ _ a.2 s.2, mul_assoc, mul_assoc, mul_assoc]
    | add t u ht hu =>
      intro s x
      simp only [map_add, LinearMap.add_apply, ht, hu, mul_add]
  let W : Submodule F (Module.End F C) :=
    { carrier := {f | ∀ (s : S) (x : C), f ((s : C) * x) = (s : C) * f x}
      add_mem' := by
        intro a b ha hb s x
        simp only [Set.mem_setOf_eq] at ha hb
        simp [ha s x, hb s x, mul_add]
      zero_mem' := by intro s x; simp
      smul_mem' := by
        intro c f hf s x
        simp only [Set.mem_setOf_eq] at hf
        simp [hf s x, mul_smul_comm] }
  have hrange : LinearMap.range Φ.toLinearMap ≤ W := by
    rintro _ ⟨t, rfl⟩
    exact hWl t

  let θ : (Fin r → S) →ₗ[F] C :=
    { toFun := fun β => ∑ k, (β k : C) * e k
      map_add' := by intro a b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c a; simp [Finset.smul_sum, smul_mul_assoc] }
  have hθ : ∀ β, θ β = ∑ k, (β k : C) * e k := fun β => rfl
  have hθinj : Function.Injective θ := by
    intro a b hab
    let wa : Fin r → L := fun k => ((memS _).1 (a k).2).choose
    let wb : Fin r → L := fun k => ((memS _).1 (b k).2).choose
    have hwa : ∀ k, ι (wa k) = a k := fun k => ((memS _).1 (a k).2).choose_spec
    have hwb : ∀ k, ι (wb k) = b k := fun k => ((memS _).1 (b k).2).choose_spec
    have h1 : θ a = ∑ k, ι (wa k) * e k := by simp [hθ, hwa]
    have h2 : θ a = ∑ k, ι (wb k) * e k := by rw [hab]; simp [hθ, hwb]
    have := (he (θ a)).unique h1 h2
    funext k
    apply Subtype.ext
    rw [← hwa, ← hwb, this]
  have hθsurj : Function.Surjective θ := by
    intro x
    obtain ⟨c, hc, -⟩ := he x
    exact ⟨fun k => ⟨ι (c k), hιS _⟩, by simp [hθ, hc]⟩
  let θe : (Fin r → S) ≃ₗ[F] C := LinearEquiv.ofBijective θ ⟨hθinj, hθsurj⟩
  have hθe : ∀ β, θe β = ∑ k, (β k : C) * e k := fun β => rfl
  have hθsmul : ∀ (s : S) (x : C), θe.symm ((s : C) * x) = fun k => s * θe.symm x k := by
    intro s x
    rw [θe.symm_apply_eq, hθe]
    conv_lhs => rw [← θe.apply_symm_apply x, hθe]
    simp [Finset.mul_sum, mul_assoc]

  have hdimC : Module.finrank F C = r * Module.finrank F S := by
    rw [← θe.finrank_eq, Module.finrank_pi_fintype]
    simp
  have hdS : n ≤ Module.finrank F S := by
    let γS : S := ⟨γ, hγS⟩
    have hmin : minpoly F γS = minpoly F γ := by
      have := minpoly.algHom_eq S.val Subtype.val_injective γS
      simpa [γS] using this.symm
    have := (linearIndependent_pow (K := F) γS).fintype_card_le_finrank
    simpa [hmin, hγ] using this
  have hsrc : Module.finrank F (S ⊗[F] Cᵐᵒᵖ) = Module.finrank F S * n ^ 2 := by
    rw [Module.finrank_tensorProduct, MulOpposite.finrank, hC]
  have hrk : Module.finrank F (LinearMap.range Φ.toLinearMap) = Module.finrank F S * n ^ 2 := by
    rw [LinearMap.finrank_range_of_inj hΦinj, hsrc]
  let Ψ : W →ₗ[F] (Fin r → Fin r → S) :=
    { toFun := fun f k => θe.symm ((f : Module.End F C) (e k))
      map_add' := by intro a b; funext k; simp
      map_smul' := by intro c a; funext k; simp }
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hfe : ∀ k, (f : Module.End F C) (e k) = 0 := by
      intro k
      have := congrFun hf k
      simpa [Ψ] using this
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨c, hc, -⟩ := he x
    rw [hc, map_sum]
    have hfW := f.2
    simp only [W, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq] at hfW
    simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show ι (c k) = ((⟨ι (c k), hιS _⟩ : S) : C) from rfl, hfW, hfe, mul_zero]
  have hW : Module.finrank F W ≤ r * (r * Module.finrank F S) := by
    have := LinearMap.finrank_le_finrank_of_injective hΨ
    simpa [Module.finrank_pi_fintype] using this
  have hrn : r ≤ n := by
    have h1 : r * n ≤ n * n := by
      calc r * n ≤ r * Module.finrank F S := Nat.mul_le_mul_left _ hdS
        _ = n * n := by rw [← hdimC, hC, sq]
    exact Nat.le_of_mul_le_mul_right h1 hn
  have hWeq : LinearMap.range Φ.toLinearMap = W := by
    apply Submodule.eq_of_le_of_finrank_le hrange
    rw [hrk]
    refine hW.trans ?_
    calc r * (r * Module.finrank F S) ≤ n * (n * Module.finrank F S) :=
          Nat.mul_le_mul hrn (Nat.mul_le_mul_right _ hrn)
      _ = Module.finrank F S * n ^ 2 := by ring

  let E : Module.End F C :=
    LinearMap.mulRight F (e i) ∘ₗ (S.val.toLinearMap ∘ₗ
      ((LinearMap.proj i' : (Fin r → S) →ₗ[F] S) ∘ₗ θe.symm.toLinearMap))
  have hE : ∀ x, E x = (θe.symm x i' : C) * e i := fun x => rfl
  have hEW : E ∈ W := by
    intro s x
    rw [hE, hE, hθsmul]
    simp [mul_assoc]
  rw [← hWeq] at hEW
  obtain ⟨t, ht⟩ := hEW
  have hrep : ∀ t : S ⊗[F] Cᵐᵒᵖ, ∃ (N : ℕ) (l : Fin N → L) (c : Fin N → C),
      ∀ x, Φ t x = ∑ k, ι (l k) * x * c k := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | tmul a b =>
      obtain ⟨w, hw⟩ := (memS a).1 a.2
      exact ⟨1, fun _ => w, fun _ => b.unop, by intro x; simp [hΦ, hw]⟩
    | add t u ht hu =>
      obtain ⟨N₁, l₁, c₁, h₁⟩ := ht
      obtain ⟨N₂, l₂, c₂, h₂⟩ := hu
      exact ⟨N₁ + N₂, Fin.append l₁ l₂, Fin.append c₁ c₂, by
        intro x; simp [Fin.sum_univ_add, h₁, h₂]⟩
  obtain ⟨N, l, c, hlc⟩ := hrep t
  refine ⟨N, l, c, fun β => ?_⟩
  set x := ∑ i'', ι (β i'') * e i'' with hx
  have hsym : θe.symm x = fun k => ⟨ι (β k), hιS _⟩ := by
    rw [θe.symm_apply_eq, hθe]
  rw [← hlc, show Φ t x = E x from congrArg (fun f => f x) ht, hE, hsym]
end GlobalTheory
