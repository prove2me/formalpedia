-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.typeChar_full_of_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:47:57.900197+00:00
-- url     : https://prove2.me/submissions/ecee3b65-63aa-4d17-94bc-04d58029fbab

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Theorems.hex_43.hex_b7.Thm_GlobalTheory_GoodCharsCompare_exists_dg_mul
import Theorems.hex_6a.hex_a6.Thm_GlobalTheory_GoodCharsCompare_blkSize_eq
import Theorems.hex_59.hex_96.Thm_GlobalTheory_GoodCharsCompare_card_blk_pos
import Theorems.hex_23.hex_88.Thm_GlobalTheory_GoodCharsCompare_exists_block
import Theorems.hex_bc.hex_ad.Thm_GlobalTheory_GoodCharsCompare_torus_coef_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ca.hex_17.Thm_GlobalTheory_GoodCharsCompare_cuspVal_eq_torusValue
import Theorems.hex_c6.hex_b3.Thm_GlobalTheory_GoodCharsCompare_dg_pos
import Theorems.hex_db.hex_35.Thm_GlobalTheory_GoodCharsCompare_exists_minpoly
import Theorems.hex_1b.hex_1d.Thm_GlobalTheory_GoodCharsCompare_exists_preimage
import Theorems.hex_a1.hex_df.Thm_GlobalTheory_GoodCharsCompare_g_pow_sub_pos
import Theorems.hex_0c.hex_7b.Thm_GlobalTheory_GoodCharsCompare_mem_orbit_of_sums
import Theorems.hex_45.hex_d8.Thm_GlobalTheory_GoodCharsCompare_mem_roots_minpoly
import Theorems.hex_a3.hex_9a.Thm_GlobalTheory_GoodCharsCompare_period_of
import Theorems.hex_12.hex_65.Thm_GlobalTheory_GoodCharsCompare_pow_dg
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_GoodCharsCompare_rootC_prim
import Theorems.hex_28.hex_f3.Thm_GlobalTheory_GoodCharsCompare_rootOfOne_eq
import Theorems.hex_36.hex_8f.Thm_GlobalTheory_GoodCharsCompare_sum_period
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
theorem _root_.solution (H : CuspidalCharacterFormula) {ι : (Fbar g)ˣ →* ℂˣ} {ω : Fbar g →*₀ ℂ}
    (hω : Function.Injective ω) (he : Ext ι ω) {r : ℕ} {f : (ZMod g)[X]} {ch : GL (Fin r) (ZMod g) → ℂ}
    (h : IndefiniteRowSideFullHecke.TameCharacterTorusValues.IsTypeChar ι f ch) : IndefiniteRowSideFullHecke.CuspValueComparison.IsTypeChar ω f ch := by
  classical
  obtain ⟨b, φ, n, σ, hL, rfl, h5⟩ := h
  obtain ⟨x₀, hx₀, hch⟩ := H g ω hω r b n σ hL.cusp
  refine ⟨b, φ, x₀, n, σ, fun c₀ hc₀ => ⟨hL.monic _ hc₀, hL.irred _ hc₀, by rw [hL.degree _ hc₀, blkSize_eq], ?_⟩,
    rfl, hL.cusp, hch, h5⟩
  have h1 : ∀ c, ∃ x : (Fbar g)ˣ, c ∈ Finset.univ.image b → φ c = minpoly (ZMod g) (x : Fbar g) := by
    intro c
    by_cases hc : c ∈ Finset.univ.image b
    · obtain ⟨x, hx⟩ := exists_minpoly (hL.monic c hc) (hL.irred c hc)
      have : x ≠ 0 := by
        rintro rfl
        exact hL.ne_X c hc (by rw [hx, minpoly.zero])
      exact ⟨Units.mk0 x this, fun _ => hx⟩
    · exact ⟨1, fun h => absurd h hc⟩
  choose x hx using h1
  have hxp : ∀ c ∈ Finset.univ.image b, (x c : Fbar g) ^ (g ^ Fintype.card {a : Fin r // b a = c} - 1) = 1 := by
    intro c hc
    rw [← blkSize_eq, ← hL.degree c hc, hx c hc]
    exact pow_dg (x c).ne_zero
  have hx₀p : ∀ c ∈ Finset.univ.image b, x₀ c ^ (g ^ Fintype.card {a : Fin r // b a = c} - 1) = 1 := by
    intro c hc
    rw [← (hx₀ c hc).2]
    exact pow_dg (hx₀ c hc).1
  have hd := card_blk_pos hc₀
  obtain ⟨j, hj⟩ := mem_orbit_of_sums (g := g) (z := ω (x c₀)) (w := ω (x₀ c₀)) hd (by
    intro m₀
    obtain ⟨y₀, hy₀, hy₀'⟩ := exists_preimage hω hd (z := rootC (g ^ Fintype.card {a : Fin r // b a = c₀} - 1) ^ m₀)
      (by rw [← pow_mul, mul_comm, pow_mul, (rootC_prim (g := g) hd).pow_eq_one, one_pow])
    have hy00 : y₀ ≠ 0 := by
      rintro rfl
      rw [zero_pow (g_pow_sub_pos hd).ne'] at hy₀
      exact zero_ne_one hy₀
    let y : ℕ → (Fbar g)ˣ := fun c => if c = c₀ then Units.mk0 y₀ hy00 else 1
    let m : ℕ → ℕ := fun c => if c = c₀ then m₀ else 0
    have hm : ∀ c, ω (y c) = rootC (g ^ Fintype.card {a : Fin r // b a = c} - 1) ^ m c := by
      intro c
      by_cases hc : c = c₀
      · subst hc
        simpa [y, m] using hy₀'
      · simp [y, m, hc]
    obtain ⟨p, hp⟩ := exists_block b (fun c => (y c : Fbar g)) (by
      intro c _
      by_cases hc : c = c₀
      · subst hc
        simpa [y] using hy₀
      · simp [y, hc])
    have e1 := hL.value x y m p (fun c hc => by rw [hx c hc]; exact minpoly.aeval _ _) hp
      (fun c _ => by rw [he, hm, rootOfOne_eq, blkSize_eq])
    rw [hch, Finset.prod_congr rfl (fun c hc => cuspVal_eq_torusValue ω (card_blk_pos hc) _ (hx₀p c hc) (hp c hc) (hm c)),
      ← Finset.mul_prod_erase _ _ hc₀, ← Finset.mul_prod_erase _ _ hc₀] at e1
    simp only [blkSize_eq, he _] at e1
    have e2 : ∀ z : ℕ → ℂ, ∏ c ∈ (Finset.univ.image b).erase c₀,
        torusValue g (Fintype.card {a : Fin r // b a = c}) (dg (y c : Fbar g)) (z c) (m c) =
        ∏ c ∈ (Finset.univ.image b).erase c₀,
        torusValue g (Fintype.card {a : Fin r // b a = c}) (dg (y c : Fbar g)) 1 0 := by
      intro z
      refine Finset.prod_congr rfl fun c hc => ?_
      simp [torusValue, m, Finset.ne_of_mem_erase hc]
    rw [e2 (fun c => ω (x₀ c)), e2 (fun c => ω (x c))] at e1
    have e3 := mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun c _ => by
      refine mul_ne_zero (torus_coef_ne (dg_pos _)) ?_
      simpa using (dg_pos _).ne') e1
    have e4 := mul_left_cancel₀ (torus_coef_ne (dg_pos _)) e3
    have hyc : (y c₀ : Fbar g) = y₀ := by simp [y]
    have hmc : m c₀ = m₀ := by simp [m]
    rw [hyc, hmc] at e4
    obtain ⟨k, hk⟩ := exists_dg_mul hd hy₀
    have s1 := sum_period (period_of ω hd (hxp _ hc₀) hy₀') k
    have s2 := sum_period (period_of ω hd (hx₀p _ hc₀) hy₀') k
    rw [← hk] at s1 s2
    rw [s1, s2, e4])
  rw [hx _ hc₀]
  exact mem_roots_minpoly.2 ⟨j, hω (by rw [hj, map_pow])⟩
end GlobalTheory.GoodCharsCompare
