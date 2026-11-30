-- Prove2me | solution 1 for GlobalTheory.ClassSumUnfold.fiber_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:28:21.221667+00:00
-- url     : https://prove2.me/submissions/7612771b-e967-4cdf-b108-66eb69838b4f

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldDoubleCosetClassSumToSubgroup
import Theorems.hex_cf.hex_27.Thm_GlobalTheory_ClassSumUnfold_mem_conj_iff
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open GlobalTheory.BCT
noncomputable section
open GlobalTheory GlobalTheory.ClassSumUnfold
open Function
variable {G H : Type} [Group G] [Group H]
namespace GlobalTheory.ClassSumUnfold
theorem _root_.solution (ι : H →* G) (hι : Injective ι) (Γ : Subgroup G) (hΓ : ∀ g, g ∈ Γ ↔ ∃ h, ι h = g)
    (T : Subgroup H) (Γ' : Subgroup G) (hΓ' : ∀ g, g ∈ Γ' ↔ ∃ t ∈ T, ι t = g) (K : Subgroup G) (x : G)
    (hfin : Finite ↥(Γ ⊓ K.map (MulAut.conj x).toMonoidHom)) (δ₀ : H ⧸ T) :
    ((fun δ : H ⧸ T => DoubleCoset.mk Γ' K ((ι (Quotient.out δ))⁻¹ * x)) ⁻¹'
        {DoubleCoset.mk Γ' K ((ι (Quotient.out δ₀))⁻¹ * x)}).Finite ∧
    ((fun δ : H ⧸ T => DoubleCoset.mk Γ' K ((ι (Quotient.out δ))⁻¹ * x)) ⁻¹'
        {DoubleCoset.mk Γ' K ((ι (Quotient.out δ₀))⁻¹ * x)}).ncard *
      Nat.card ↥(Γ' ⊓ K.map (MulAut.conj (Quotient.out
        (DoubleCoset.mk Γ' K ((ι (Quotient.out δ₀))⁻¹ * x)))).toMonoidHom) =
      Nat.card ↥(Γ ⊓ K.map (MulAut.conj x).toMonoidHom) := by
  classical
  have hT : ∀ h, h ∈ T ↔ ι h ∈ Γ' := fun h => by
    rw [hΓ']
    exact ⟨fun h' => ⟨h, h', rfl⟩, fun ⟨t, ht, e⟩ => hι e ▸ ht⟩
  have hιΓ : ∀ h, ι h ∈ Γ := fun h => (hΓ _).2 ⟨h, rfl⟩
  have hΓ'Γ : ∀ g, g ∈ Γ' → g ∈ Γ := fun g hg => by
    obtain ⟨t, -, rfl⟩ := (hΓ' g).1 hg
    exact hιΓ t
  set S : Subgroup H := (Γ ⊓ K.map (MulAut.conj x).toMonoidHom).comap ι with hSdef
  have hS : ∀ h, h ∈ S ↔ x⁻¹ * ι h * x ∈ K := fun h => by
    simp only [hSdef, Subgroup.mem_comap, Subgroup.mem_inf, mem_conj_iff]
    exact ⟨fun h' => h'.2, fun h' => ⟨hιΓ h, h'⟩⟩
  have hcardS : Nat.card S = Nat.card ↥(Γ ⊓ K.map (MulAut.conj x).toMonoidHom) := by
    rw [← Subgroup.card_map_of_injective (K := S) hι, hSdef, Subgroup.map_comap_eq]
    congr 2
    refine inf_eq_right.2 (fun g hg => ?_)
    obtain ⟨h, rfl⟩ := (hΓ g).1 (Subgroup.mem_inf.1 hg).1
    exact ⟨h, rfl⟩
  haveI : Finite S := Nat.finite_of_card_ne_zero (hcardS ▸ (Nat.card_pos).ne')
  set h₀ := Quotient.out δ₀ with hh₀
  have hδ₀ : ((h₀ : H) : H ⧸ T) = δ₀ := QuotientGroup.out_eq' δ₀
  have hsm : ∀ s : S, s • δ₀ = (((s : H) * h₀ : H) : H ⧸ T) := fun s => by
    rw [← hδ₀]
    first
    | rfl
    | simp [Subgroup.smul_def, MulAction.Quotient.smul_mk]
  have hfo : (fun δ : H ⧸ T => DoubleCoset.mk Γ' K ((ι (Quotient.out δ))⁻¹ * x)) ⁻¹'
      {DoubleCoset.mk Γ' K ((ι h₀)⁻¹ * x)} = MulAction.orbit S δ₀ := by
    ext δ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, MulAction.mem_orbit_iff]
    constructor
    · intro he
      obtain ⟨g', hg', k, hk, e⟩ := (DoubleCoset.eq Γ' K _ _).1 he
      obtain ⟨t, ht, rfl⟩ := (hΓ' g').1 hg'
      have e' : (ι h₀)⁻¹ = ι t * ((ι (Quotient.out δ))⁻¹ * x) * k * x⁻¹ := by
        rw [← e]; group
      have hsK : x⁻¹ * ι (Quotient.out δ * t⁻¹ * h₀⁻¹) * x = k := by
        simp only [map_mul, map_inv]
        rw [e']; group
      refine ⟨⟨Quotient.out δ * t⁻¹ * h₀⁻¹, (hS _).2 (hsK ▸ hk)⟩, ?_⟩
      rw [hsm]
      conv_rhs => rw [← QuotientGroup.out_eq' δ]
      rw [QuotientGroup.eq]
      have : (Quotient.out δ * t⁻¹ * h₀⁻¹ * h₀)⁻¹ * Quotient.out δ = t := by group
      simp only [this]
      exact ht
    · rintro ⟨s, rfl⟩
      obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul T ((s : H) * h₀)
      rw [hsm, ht, DoubleCoset.eq]
      refine ⟨ι t, (hT t).1 t.2, x⁻¹ * ι s * x, (hS s).1 s.2, ?_⟩
      simp only [map_mul, map_inv]
      group
  obtain ⟨g', k, hg', hk, hy⟩ := DoubleCoset.mk_out_eq_mul Γ' K ((ι h₀)⁻¹ * x)
  set y := Quotient.out (DoubleCoset.mk Γ' K ((ι h₀)⁻¹ * x)) with hydef
  set a := g' * (ι h₀)⁻¹ with hadef
  let φ : S →* G := (MulAut.conj a).toMonoidHom.comp (ι.comp S.subtype)
  have hφ : ∀ s : S, φ s = a * ι s * a⁻¹ := fun s => rfl
  have hφi : Injective φ := by
    intro s s' e
    rw [hφ, hφ] at e
    exact Subtype.ext (hι (by simpa using e))
  have hstab : ∀ s : S, s ∈ MulAction.stabilizer S δ₀ ↔ ι ((s : H) * h₀)⁻¹ * ι h₀ ∈ Γ' := fun s => by
    rw [MulAction.mem_stabilizer_iff, hsm]
    conv_lhs => rw [← hδ₀]
    rw [QuotientGroup.eq, hT, map_mul]
  have hmap : (MulAction.stabilizer S δ₀).map φ = Γ' ⊓ K.map (MulAut.conj y).toMonoidHom := by
    ext z
    rw [Subgroup.mem_inf, mem_conj_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' := (hstab s).1 hs
      have hsK := (hS s).1 s.2
      constructor
      · have : φ s = g' * (ι ((s : H) * h₀)⁻¹ * ι h₀)⁻¹ * g'⁻¹ := by
          rw [hφ]; simp only [hadef, map_mul, map_inv]; group
        rw [this]
        exact Γ'.mul_mem (Γ'.mul_mem hg' (Γ'.inv_mem hs')) (Γ'.inv_mem hg')
      · have : y⁻¹ * φ s * y = k⁻¹ * (x⁻¹ * ι s * x) * k := by
          rw [hφ, hy]; simp only [hadef]; group
        rw [this]
        exact K.mul_mem (K.mul_mem (K.inv_mem hk) hsK) hk
    · rintro ⟨hz1, hz2⟩
      have hΓz : a⁻¹ * z * a ∈ Γ := by
        simp only [hadef]
        exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (Γ.mul_mem (hΓ'Γ _ hg') (Γ.inv_mem (hιΓ h₀)))) (hΓ'Γ _ hz1))
          (Γ.mul_mem (hΓ'Γ _ hg') (Γ.inv_mem (hιΓ h₀)))
      obtain ⟨s, hs⟩ := (hΓ _).1 hΓz
      have hsS : s ∈ S := by
        rw [hS, hs]
        have : x⁻¹ * (a⁻¹ * z * a) * x = k * (y⁻¹ * z * y) * k⁻¹ := by
          rw [hy]; simp only [hadef]; group
        rw [this]
        exact K.mul_mem (K.mul_mem hk hz2) (K.inv_mem hk)
      refine ⟨⟨s, hsS⟩, (hstab _).2 ?_, ?_⟩
      · have : ι (s * h₀)⁻¹ * ι h₀ = g'⁻¹ * z⁻¹ * g' := by
          simp only [map_mul, map_inv]
          rw [hs]; simp only [hadef]; group
        rw [this]
        exact Γ'.mul_mem (Γ'.mul_mem (Γ'.inv_mem hg') (Γ'.inv_mem hz1)) hg'
      · rw [hφ]
        show a * ι s * a⁻¹ = z
        rw [hs]; group
  have hcst : Nat.card (MulAction.stabilizer S δ₀) = Nat.card ↥(Γ' ⊓ K.map (MulAut.conj y).toMonoidHom) := by
    rw [← hmap, Subgroup.card_map_of_injective hφi]
  refine ⟨?_, ?_⟩
  · rw [hfo]
    exact Set.finite_range _
  · rw [hfo, ← hcst, ← MulAction.index_stabilizer, mul_comm, Subgroup.card_mul_index, hcardS]
end GlobalTheory.ClassSumUnfold
