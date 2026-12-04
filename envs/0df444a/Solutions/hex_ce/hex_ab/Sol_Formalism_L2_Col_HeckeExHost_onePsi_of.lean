-- Prove2me | solution 1 for Formalism.L2.Col.HeckeExHost.onePsi_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:06:59.280755+00:00
-- url     : https://prove2.me/submissions/13e3a8df-e660-44fa-9635-55a91da12538

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Theorems.hex_95.hex_e9.Thm_Formalism_L2_Col_HeckeExHost_exists_pair
import Theorems.hex_b4.hex_fa.Thm_Formalism_L2_Col_HeckeExHost_fixF_of
import Theorems.hex_52.hex_8e.Thm_Formalism_L2_Col_HeckeExHost_conj_alg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeExHost
open Formalism.L2.Host Formalism.L2.Host.CharEx Formalism.L2.Col.HeckeEx Formalism.L2.DIV
open scoped Pointwise
variable {X : Fields}
open Classical
namespace Formalism.L2.Col.HeckeExHost
theorem _root_.solution (hX : X.Ok) (σ₀ : X.K →+* ℂ) {s0 : X.E} (hne : s0 ≠ 0) (hc : star s0 = -s0)
    (hpos : ∀ i, ∃ r : ℝ, 0 < r ∧ X.embC σ₀ i s0 = Complex.I * r) (w : InfinitePlace X.F) :
    (Finset.univ.filter (fun i => InfinitePlace.mk (X.embC σ₀ i) ∈ aboveInf (L := X.E) X.F w)).card = 1 := by

  have hinj : Function.Injective (X.embC σ₀) := by
    intro τ τ' h
    apply hX.emb_inj
    ext x
    exact σ₀.injective (RingHom.congr_fun h x)
  let Φ : X.Tau ⊕ X.Tau → (X.E →+* ℂ) := Sum.elim (X.embC σ₀) fun τ => (starRingEnd ℂ).comp (X.embC σ₀ τ)
  have hΦ : Function.Injective Φ := by
    have hcs : ∀ τ τ', X.embC σ₀ τ ≠ (starRingEnd ℂ).comp (X.embC σ₀ τ') := by
      intro τ τ' h
      obtain ⟨r, hr, h1⟩ := hpos τ
      obtain ⟨r', hr', h2⟩ := hpos τ'
      have h3 := RingHom.congr_fun h s0
      rw [RingHom.comp_apply, h1, h2, map_mul, Complex.conj_I, Complex.conj_ofReal] at h3
      have h4 := congrArg Complex.im h3
      simp at h4
      linarith
    rintro (τ | τ) (τ' | τ') h
    · exact congrArg Sum.inl (hinj h)
    · exact absurd h (hcs τ τ')
    · exact absurd h.symm (hcs τ' τ)
    · congr 1
      apply hinj
      ext x
      have := RingHom.congr_fun h x
      simp only [Φ, Sum.elim_inr, RingHom.comp_apply] at this
      exact (starRingEnd ℂ).injective this
  have hcardE : Fintype.card (X.E →+* ℂ) = 2 * Fintype.card X.Tau := by
    rw [Embeddings.card, ← Module.finrank_mul_finrank ℚ X.F X.E, hX.rankE, hX.card_Tau, mul_comm]
  have hsurj : Function.Surjective Φ := by
    have hc2 : Fintype.card (X.Tau ⊕ X.Tau) = Fintype.card (X.E →+* ℂ) := by
      rw [Fintype.card_sum, hcardE]; ring
    exact ((Fintype.bijective_iff_injective_and_card Φ).2 ⟨hΦ, hc2⟩).2

  have hs2 : ∃ a : X.F, algebraMap X.F X.E a = s0 ^ 2 := fixF_of hX hne hc _ (by rw [star_pow, hc]; ring)
  have huniq : ∀ i τ, (InfinitePlace.mk (X.embC σ₀ i)).comap (algebraMap X.F X.E) =
      (InfinitePlace.mk (X.embC σ₀ τ)).comap (algebraMap X.F X.E) → i = τ := by
    intro i τ h
    have hagree : ∀ a : X.F, X.embC σ₀ i (algebraMap X.F X.E a) = X.embC σ₀ τ (algebraMap X.F X.E a) := by
      rw [InfinitePlace.comap_mk, InfinitePlace.comap_mk, InfinitePlace.mk_eq_iff] at h
      intro a
      rcases h with h | h
      · exact RingHom.congr_fun h a
      · have h1 := RingHom.congr_fun h a
        rw [ComplexEmbedding.conjugate_coe_eq] at h1
        change starRingEnd ℂ (X.embC σ₀ i (algebraMap X.F X.E a)) = _ at h1
        rw [conj_alg hX] at h1
        exact h1
    obtain ⟨r, hr, h1⟩ := hpos i
    obtain ⟨r', hr', h2⟩ := hpos τ
    obtain ⟨a2, ha2⟩ := hs2
    have hrr : r = r' := by
      have h3 := hagree a2
      rw [ha2, map_pow, map_pow, h1, h2] at h3
      have h4 : ((r : ℂ) ^ 2) = (r' : ℂ) ^ 2 := by
        have : (Complex.I * r) ^ 2 = -(r : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
        have h' : (Complex.I * r') ^ 2 = -(r' : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
        rw [this, h'] at h3
        linear_combination -h3
      have h5 : r ^ 2 = r' ^ 2 := by exact_mod_cast h4
      nlinarith [sq_nonneg (r - r'), sq_nonneg (r + r')]
    apply hinj
    ext x
    obtain ⟨a, b, rfl⟩ := exists_pair hX hne hc x
    rw [map_add, map_add, map_mul, map_mul, hagree a, hagree b, h1, h2, hrr]

  have : Algebra.IsAlgebraic X.F X.E := inferInstance
  obtain ⟨w', hw'⟩ := InfinitePlace.comap_surjective (k := X.F) (K := X.E) w
  obtain ⟨τ, hτ⟩ : ∃ τ, InfinitePlace.mk (X.embC σ₀ τ) = w' := by
    obtain ⟨t, ht⟩ := hsurj w'.embedding
    rcases t with τ | τ
    · exact ⟨τ, by rw [show X.embC σ₀ τ = w'.embedding from ht, InfinitePlace.mk_embedding]⟩
    · refine ⟨τ, ?_⟩
      have : (starRingEnd ℂ).comp (X.embC σ₀ τ) = w'.embedding := ht
      have h2 : (starRingEnd ℂ).comp (X.embC σ₀ τ) = ComplexEmbedding.conjugate (X.embC σ₀ τ) := by ext x; rfl
      rw [← InfinitePlace.mk_conjugate_eq, ← h2, this, InfinitePlace.mk_embedding]
  rw [Finset.card_eq_one]
  refine ⟨τ, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, aboveInf]
    rw [hτ]
    exact hw'
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, aboveInf] at hi
    exact huniq i τ (by rw [hi, hτ]; exact hw'.symm)
end Formalism.L2.Col.HeckeExHost
