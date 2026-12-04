-- Prove2me | solution 2 for Formalism.IndefR.Fock.DeltaPf.fockF_mul_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:24:44.196678+00:00
-- url     : https://prove2.me/submissions/4b7cdcde-6d81-4363-ba55-1ae646e8669b

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
import Theorems.hex_76.hex_f2.Thm_Formalism_IndefR_Fock_DeltaPf_fockF_eq_sum_of_subset
import Theorems.hex_3a.hex_de.Thm_Formalism_IndefR_Fock_DeltaPf_split_unique
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL
namespace Formalism.IndefR.Fock.DeltaPf
theorem _root_.solution {σ : Type*} {A B : Set σ} (hAB : Disjoint A B) {P Q : MvPolynomial σ ℂ}
    (hP : P ∈ supported ℂ A) (hQ : Q ∈ supported ℂ B) :
    fockF (P * Q) (P * Q) = fockF P P * fockF Q Q := by
  classical
  have hPs : ∀ x ∈ P.support, (↑x.support : Set σ) ⊆ A := fun x hx k hk =>
    (MvPolynomial.mem_supported.1 hP) (Finset.mem_coe.2 ((MvPolynomial.mem_vars k).2 ⟨x, hx, Finset.mem_coe.1 hk⟩))
  have hQs : ∀ y ∈ Q.support, (↑y.support : Set σ) ⊆ B := fun y hy k hk =>
    (MvPolynomial.mem_supported.1 hQ) (Finset.mem_coe.2 ((MvPolynomial.mem_vars k).2 ⟨y, hy, Finset.mem_coe.1 hk⟩))
  have hcoeff : ∀ x ∈ P.support, ∀ y ∈ Q.support, (P * Q).coeff (x + y) = P.coeff x * Q.coeff y := by
    intro x hx y hy
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_single (x, y) ?_ ?_
    · rintro ⟨u, v⟩ huv hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      by_cases hu : u ∈ P.support
      · by_cases hv : v ∈ Q.support
        · exact absurd (Prod.ext_iff.2 (split_unique hAB (hPs u hu) (hQs v hv) (hPs x hx) (hQs y hy) huv)) hne
        · rw [MvPolynomial.mem_support_iff, not_not] at hv
          rw [hv, mul_zero]
      · rw [MvPolynomial.mem_support_iff, not_not] at hu
        rw [hu, zero_mul]
    · intro hn
      exact (hn (by simp)).elim
  have hw : ∀ x ∈ P.support, ∀ y ∈ Q.support,
      (∏ k ∈ (x + y).support, ((x + y) k).factorial) =
        (∏ k ∈ x.support, (x k).factorial) * ∏ k ∈ y.support, (y k).factorial := by
    intro x hx y hy
    have hd : Disjoint x.support y.support := by
      rw [Finset.disjoint_left]
      intro k hkx hky
      exact Set.disjoint_left.1 hAB (hPs x hx (Finset.mem_coe.2 hkx)) (hQs y hy (Finset.mem_coe.2 hky))
    rw [Finsupp.support_add_eq hd, Finset.prod_union hd]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_
      have h0 : y k = 0 := by simpa using Finset.disjoint_left.1 hd hk
      simp [h0]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have h0 : x k = 0 := by simpa using Finset.disjoint_right.1 hd hk
      simp [h0]
  have hinj : ∀ p ∈ P.support ×ˢ Q.support, ∀ q ∈ P.support ×ˢ Q.support, p.1 + p.2 = q.1 + q.2 → p = q := by
    intro p hp q hq h
    rw [Finset.mem_product] at hp hq
    obtain ⟨h1, h2⟩ := split_unique hAB (hPs _ hp.1) (hQs _ hp.2) (hPs _ hq.1) (hQs _ hq.2) h
    exact Prod.ext h1 h2
  have hsub : (P * Q).support ⊆ (P.support ×ˢ Q.support).image (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => p.1 + p.2) := by
    intro m hm
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P Q hm)
    exact Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩
  rw [fockF_eq_sum_of_subset hsub, Finset.sum_image (by
    intro p hp q hq h
    exact hinj p hp q hq h), Finset.sum_product]
  unfold fockF
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  simp only [hcoeff x hx y hy, hw x hx y hy, star_mul', Nat.cast_mul]
  ring
end Formalism.IndefR.Fock.DeltaPf
