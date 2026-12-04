-- Prove2me | solution 1 for Formalism.L2.Col.trRep_asAlgebraHom_ne_zero_of_mul_v0eZ_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:35:40.99222+00:00
-- url     : https://prove2.me/submissions/dc4d9dde-3a7a-44b0-a11d-6fa7bc4b3e2f

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_a1.hex_6a.Thm_Formalism_L2_Col_centralIdempotent_coeff
import Theorems.hex_3d.hex_b9.Thm_Formalism_L2_Col_representation_asAlgebraHom_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_3b.Thm_Formalism_L2_Col_GSD_orbFun_mem
import Theorems.hex_16.hex_c5.Thm_Formalism_L2_Col_GSD_orbFun_smul
import Theorems.hex_e6.hex_b0.Thm_Formalism_L2_Col_trRep_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_af.hex_58.Thm_Formalism_L2_DIV_coeff_mul_fin
import Theorems.hex_4b.hex_1b.Thm_Formalism_L2_DIV_eq_sum_single
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG) {A : Type} [Group A] [Fintype A]
  (ι : A →* GLG X.E n SG) (hι : ∀ a w, (Λ w).NormBy (ι a w))
  {M : Type} [Group M] [Fintype M] (j : M →* A) (ε : M →* X.Kˣ)
namespace Formalism.L2.Col
theorem _root_.solution (hj : Function.Injective j)
    (hscal : ∀ (ζ : M) (φ : (formGSD C Λ).EqFun), trRep C Λ ι hι (j ζ) φ = ((ε ζ : X.Kˣ) : X.K) • φ)
    (d : DecoSet X.E n ST SG) (v : C.V) (hv0 : v ≠ 0)
    (hfix : ∀ (γ : UF X.E n) (h : ↥Λ.grp), (γ, h.1) • d = d → ((Λ.chr h : X.Kˣ) : X.K) • C.rho γ v = v)
    (hfree : ∀ (γ : UF X.E n) (h : ↥Λ.grp) (t : A), (γ, h.1 * ι t) • d = d → ∃ ζ, j ζ = t)
    (a : MonoidAlgebra X.K A) (ha : a * v0eZ j ε ≠ 0) : (trRep C Λ ι hι).asAlgebraHom a ≠ 0 := by
  classical
  have hcard : (Fintype.card M : X.K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hv : ∀ g : (formGSD C Λ).G, g • d = d → (formGSD C Λ).ρ g v = v := by
    rintro ⟨γ, h⟩ hg
    exact hfix γ h hg
  let φ0 : (formGSD C Λ).EqFun := ⟨(formGSD C Λ).orbFun d v, GSD.orbFun_mem hv⟩
  have hφd : (φ0 : DecoSet X.E n ST SG → C.V) d = v := by
    have h1 := GSD.orbFun_smul hv 1
    rw [one_smul, map_one] at h1
    exact h1
  have hval : ∀ u : A, (φ0 : DecoSet X.E n ST SG → C.V) (((1 : UF X.E n), ι u) • d) =
      ((Fintype.card M : X.K) * (v0eZ j ε).coeff u) • v := by
    intro u
    by_cases hu : ∃ ζ, j ζ = u
    · obtain ⟨ζ0, rfl⟩ := hu
      have h1 : ((trRep C Λ ι hι (j ζ0⁻¹) φ0 : (formGSD C Λ).EqFun) : DecoSet X.E n ST SG → C.V) d =
          ((((ε ζ0⁻¹ : X.Kˣ) : X.K) • φ0 : (formGSD C Λ).EqFun) : DecoSet X.E n ST SG → C.V) d := by
        rw [hscal]
      rw [trRep_apply] at h1
      simp only [map_inv, inv_inv] at h1
      rw [h1, Submodule.coe_smul, Pi.smul_apply, hφd, centralIdempotent_coeff,
        Finset.sum_eq_single_of_mem ζ0 (Finset.mem_univ _) (fun b _ hb => if_neg (fun e => hb (hj e))), if_pos rfl,
        ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
    · have h0 : (v0eZ j ε).coeff u = 0 := by
        rw [centralIdempotent_coeff]
        exact Finset.sum_eq_zero fun ζ _ => if_neg fun e => hu ⟨ζ, e⟩
      rw [h0, mul_zero, zero_smul]
      show (formGSD C Λ).orbFun d v _ = 0
      unfold GSD.orbFun
      rw [dif_neg]
      rintro ⟨⟨γ, h⟩, hg⟩
      obtain ⟨h', e1, -⟩ := Λ.normBy (ι u) (fun w => hι u w) h
      apply hu
      have hst : ((γ, h'.1 * ι u⁻¹) : UF X.E n × GLG X.E n SG) = ((1 : UF X.E n), ι u)⁻¹ * (γ, h.1) :=
        Prod.ext (by simp) (by simp only [Prod.snd_mul, Prod.snd_inv, map_inv]; exact e1.symm)
      have hg' : ((γ, h.1) : UF X.E n × GLG X.E n SG) • d = ((1 : UF X.E n), ι u) • d := hg
      obtain ⟨ζ, hζ⟩ := hfree γ h' u⁻¹ (by rw [hst, mul_smul, hg', inv_smul_smul])
      exact ⟨ζ⁻¹, by rw [map_inv, hζ, inv_inv]⟩
  have hterm : ∀ t s : A, ((trRep C Λ ι hι t φ0 : (formGSD C Λ).EqFun) : DecoSet X.E n ST SG → C.V)
      (((1 : UF X.E n), ι s) • d) = ((Fintype.card M : X.K) * (v0eZ j ε).coeff (t⁻¹ * s)) • v := by
    intro t s
    rw [trRep_apply, smul_smul, Prod.mk_mul_mk, one_mul, ← map_inv, ← map_mul, hval]
  have hall : ∀ s : A, ((((trRep C Λ ι hι).asAlgebraHom a) φ0 : (formGSD C Λ).EqFun) : DecoSet X.E n ST SG → C.V)
      (((1 : UF X.E n), ι s) • d) = ((Fintype.card M : X.K) * (a * v0eZ j ε).coeff s) • v := by
    intro s
    rw [representation_asAlgebraHom_sum, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    simp only [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, hterm, smul_smul]
    rw [← Finset.sum_smul, coeff_mul_fin, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  intro hz
  apply ha
  have hc : ∀ s : A, (a * v0eZ j ε).coeff s = 0 := by
    intro s
    have h1 := hall s
    rw [hz] at h1
    have h2 : ((Fintype.card M : X.K) * (a * v0eZ j ε).coeff s) • v = 0 := by
      rw [← h1]
      rfl
    exact (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv0)).resolve_left hcard
  rw [eq_sum_single (a * v0eZ j ε)]
  exact Finset.sum_eq_zero fun t _ => by rw [hc t, MonoidAlgebra.single_zero]
end Formalism.L2.Col
