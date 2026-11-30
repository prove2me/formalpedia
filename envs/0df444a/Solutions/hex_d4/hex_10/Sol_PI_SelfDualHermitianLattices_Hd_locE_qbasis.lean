-- Prove2me | solution 1 for PI.SelfDualHermitianLattices.Hd.locE_qbasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:12.540367+00:00
-- url     : https://prove2.me/submissions/c7d2a17e-31d6-41d1-9054-a95f30fcc53a

import Definitions.hex_c4.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_IsSelfDual
import Definitions.hex_0d.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_LocEExistsDelta
import Theorems.hex_b9.hex_f6.Thm_PI_SelfDualHermitianLattices_Hd_locE_cj_mem
import Theorems.hex_35.hex_35.Thm_PI_SelfDualHermitianLattices_Hd_locE_algMap_mem
import Theorems.hex_67.hex_47.Thm_PI_SelfDualHermitianLattices_Hd_locE_exists_delta
import Theorems.hex_0a.hex_6f.Thm_PI_SelfDualHermitianLattices_Hd_locE_decomp
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
noncomputable section
open scoped Classical
set_option linter.style.haveILetI false
open ValuativeRel
open PI PI.SelfDualHermitianLattices PI.SelfDualHermitianLattices.Hd
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace PI.SelfDualHermitianLattices.Hd
theorem _root_.solution (L : LocE F E) [IsNonarchimedeanLocalField F] [CharZero F] : Nonempty (QBasis L) := by
  obtain ⟨δ, hδO, hδ0, hcj, d, hd0, hd⟩ := locE_exists_delta L
  set e : F := (2 * d)⁻¹ with he
  have he0 : e ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hd0)
  let I : Ideal 𝒪[F] :=
    { carrier := {c | ∃ a : F, algebraMap F E a + algebraMap F E ((c : F) * e) * δ ∈ L.O}
      add_mem' := by
        rintro c1 c2 ⟨a1, h1⟩ ⟨a2, h2⟩
        refine ⟨a1 + a2, ?_⟩
        have : algebraMap F E (a1 + a2) + algebraMap F E (((c1 + c2 : 𝒪[F]) : F) * e) * δ =
            (algebraMap F E a1 + algebraMap F E ((c1 : F) * e) * δ) +
              (algebraMap F E a2 + algebraMap F E ((c2 : F) * e) * δ) := by
          push_cast; simp only [map_add, add_mul, map_mul]; ring
        rw [this]; exact add_mem h1 h2
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c x ⟨a, h⟩
        refine ⟨(c : F) * a, ?_⟩
        have : algebraMap F E ((c : F) * a) + algebraMap F E (((c • x : 𝒪[F]) : F) * e) * δ =
            algebraMap F E (c : F) * (algebraMap F E a + algebraMap F E ((x : F) * e) * δ) := by
          simp only [smul_eq_mul]; push_cast; ring
        rw [this]; exact mul_mem ((locE_algMap_mem L).mpr c.2) h }

  have hcoord : ∀ x ∈ L.O, ∀ a b : F, x = algebraMap F E a + algebraMap F E b * δ →
      ∃ c : 𝒪[F], c ∈ I ∧ (c : F) * e = b := by
    intro x hx a b hxab
    have hm : (x - L.cj x) * δ = algebraMap F E (2 * b * d) := by
      rw [hxab, map_add, map_mul, hcj, AlgEquiv.commutes, AlgEquiv.commutes, map_mul, map_mul, ← hd,
        map_ofNat]; ring
    have hmem : 2 * b * d ∈ 𝒪[F] := by
      rw [← locE_algMap_mem L, ← hm]
      exact mul_mem (sub_mem hx (locE_cj_mem L hx)) hδO
    refine ⟨⟨2 * b * d, hmem⟩, ⟨a, ?_⟩, ?_⟩
    · have : (2 * b * d) * e = b := by rw [he]; field_simp
      simp only [this]; rw [← hxab]; exact hx
    · show 2 * b * d * e = b
      rw [he]; field_simp
  set c0 := Submodule.IsPrincipal.generator I with hc0
  have hI : I = Ideal.span {c0} := (Ideal.span_singleton_generator I).symm
  obtain ⟨a0, ha0⟩ : c0 ∈ I := Submodule.IsPrincipal.generator_mem I
  have hc0ne : (c0 : F) ≠ 0 := by
    intro h
    have hc : c0 = 0 := Subtype.ext h
    rw [← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero] at hc
    obtain ⟨c, hcI, hce⟩ := hcoord δ hδO 0 1 (by simp)
    rw [hc] at hcI
    have : c = 0 := (Submodule.mem_bot _).mp hcI
    rw [this] at hce; simp at hce
  set ω := algebraMap F E a0 + algebraMap F E ((c0 : F) * e) * δ with hωdef
  have hnot : ω ∉ Set.range (algebraMap F E) := by
    rintro ⟨f, hf⟩
    have hce : (c0 : F) * e ≠ 0 := mul_ne_zero hc0ne he0
    have hδF : δ = algebraMap F E ((f - a0) / ((c0 : F) * e)) := by
      have hu : IsUnit (algebraMap F E ((c0 : F) * e)) := (IsUnit.mk0 _ hce).map _
      apply hu.mul_left_cancel
      rw [← map_mul, mul_div_cancel₀ _ hce, map_sub, hf, hωdef]; ring
    apply hδ0
    have h2 : L.cj δ = δ := by rw [hδF, AlgEquiv.commutes]
    rw [hcj] at h2
    have : (2 : E) * δ = 0 := by linear_combination (-1 : E) * h2
    have h2u : IsUnit (2 : E) := by
      have := ((IsUnit.mk0 (2 : F) two_ne_zero).map (algebraMap F E)); rwa [map_ofNat] at this
    exact (h2u.mul_right_eq_zero).mp this
  have hfixT : L.cj (ω + L.cj ω) = ω + L.cj ω := by rw [map_add, L.cj_cj, add_comm]
  obtain ⟨T, hT⟩ := (L.cj_fix _).mp hfixT
  have hfixN : L.cj (ω * L.cj ω) = ω * L.cj ω := by rw [map_mul, L.cj_cj, mul_comm]
  obtain ⟨Nn, hN⟩ := (L.cj_fix _).mp hfixN
  have hTm : T ∈ 𝒪[F] := by rw [← locE_algMap_mem L, hT]; exact add_mem ha0 (locE_cj_mem L ha0)
  have hNm : Nn ∈ 𝒪[F] := by rw [← locE_algMap_mem L, hN]; exact mul_mem ha0 (locE_cj_mem L ha0)
  refine ⟨⟨ω, ha0, hnot, ⟨T, hTm⟩, ⟨Nn, hNm⟩, ?_, hN.symm, ?_⟩⟩
  · show L.cj ω = algebraMap F E T - ω
    rw [hT]; ring
  · intro x hx
    obtain ⟨a, b, hab⟩ := locE_decomp L hcj hd0 hd x
    obtain ⟨c, hcI, hce⟩ := hcoord x hx a b hab
    rw [hI] at hcI
    obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp hcI
    have hrest : x - algebraMap F E (m : F) * ω = algebraMap F E (a - (m : F) * a0) := by
      rw [hab, hωdef, ← hce, ← hm]; push_cast; ring
    have hmem : a - (m : F) * a0 ∈ 𝒪[F] := by
      rw [← locE_algMap_mem L, ← hrest]
      exact sub_mem hx (mul_mem ((locE_algMap_mem L).mpr m.2) ha0)
    refine ⟨⟨_, hmem⟩, m, ?_⟩
    show x = algebraMap F E (a - (m : F) * a0) + algebraMap F E (m : F) * ω
    rw [← hrest]; ring
end PI.SelfDualHermitianLattices.Hd
