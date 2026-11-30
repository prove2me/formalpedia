-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DiracK.dirac_sq_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:16:25.276611+00:00
-- url     : https://prove2.me/submissions/5a896bfa-8c9b-4925-a89b-c0f9d9d93204

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
import Theorems.hex_04.hex_73.Thm_GlobalTheory_CompanionTheory_DiracK_half_eq
import Theorems.hex_1c.hex_32.Thm_GlobalTheory_CompanionTheory_DiracK_sq_sym
import Theorems.hex_a0.hex_4c.Thm_GlobalTheory_CompanionTheory_DiracK_delta4
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]
namespace GlobalTheory.CompanionTheory.DiracK
theorem _root_.solution (p k g : Fin n → Fin n → A)
    (hg : ∀ a b d e, g a b * g d e + g d e * g a b = if a = e ∧ b = d then (2 : ℂ) • (1 : A) else 0)
    (hp : ∀ a b c d, p a b * p c d - p c d * p a b = (if b = c then k a d else 0) - (if d = a then k c b else 0))
    (hpg : ∀ a b c d, p a b * g c d = g c d * p a b) :
    (∑ a, ∑ b, p a b * g b a) * (∑ a, ∑ b, p a b * g b a) =
      ∑ a, ∑ b, p a b * p b a -
        2 * ∑ a, ∑ d, k a d * ((1 / 2 : ℂ) • ∑ e, g d e * g e a - if d = a then ((n : ℂ) / 2) • (1 : A) else 0) := by
  have hD : ∑ a, ∑ b, p a b * g b a = ∑ i : Fin n × Fin n, p i.1 i.2 * g i.2 i.1 :=
    (Fintype.sum_prod_type (fun i : Fin n × Fin n => p i.1 i.2 * g i.2 i.1)).symm
  have hs := sq_sym (fun i : Fin n × Fin n => p i.1 i.2) (fun i => g i.2 i.1) (fun i j => hpg _ _ _ _)
  rw [← hD] at hs
  simp only [Fintype.sum_prod_type] at hs
  have hAn : ∀ a b c d, g b a * g d c + g d c * g b a =
      if c = b then (if d = a then (2 : ℂ) • (1 : A) else 0) else 0 := by
    intro a b c d
    have e : (b = c ∧ a = d) ↔ (c = b ∧ d = a) :=
      ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
    rw [hg b a d c]
    simp only [e]
    by_cases h1 : c = b <;> by_cases h2 : d = a <;> simp [h1, h2]
  simp only [hAn] at hs
  have T1 : ∑ a, ∑ b, ∑ c, ∑ d, p a b * p c d * (if c = b then (if d = a then (2 : ℂ) • (1 : A) else 0) else 0) =
      ∑ a, ∑ b, (2 : ℂ) • (p a b * p b a) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => delta4 (fun c d => p a b * p c d) a b
  have T2 : ∑ a, ∑ b, ∑ c, ∑ d, (p a b * p c d - p c d * p a b) *
      (if c = b then (if d = a then (2 : ℂ) • (1 : A) else 0) else 0) = 0 := by
    have e : ∑ a, ∑ b, ∑ c, ∑ d, (p a b * p c d - p c d * p a b) *
        (if c = b then (if d = a then (2 : ℂ) • (1 : A) else 0) else 0) =
        ∑ a, ∑ b, (2 : ℂ) • (p a b * p b a - p b a * p a b) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        delta4 (fun c d => p a b * p c d - p c d * p a b) a b
    rw [e]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm]
  set U : Fin n → Fin n → A := fun a d => ∑ e, g d e * g e a with hU
  have Q1 : ∑ a, ∑ b, ∑ c, ∑ d, (if b = c then k a d else 0) * (g b a * g d c) =
      ∑ a, ∑ d, k a d * ((n : ℂ) • (if a = d then (2 : ℂ) • (1 : A) else 0) - U a d) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : ∀ b, ∑ c, ∑ d, (if b = c then k a d else 0) * (g b a * g d c) = ∑ d, k a d * (g b a * g d b) := by
      intro b
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hc
        simp [Ne.symm hc]
      · simp
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have e2 : ∀ b, g b a * g d b = (if a = d then (2 : ℂ) • (1 : A) else 0) - g d b * g b a := by
      intro b
      have := hg b a d b
      simp only [true_and] at this
      exact eq_sub_of_add_eq this
    simp only [e2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
    rfl
  have Q2 : ∑ a, ∑ b, ∑ c, ∑ d, (if d = a then k c b else 0) * (g b a * g d c) = ∑ a, ∑ d, k a d * U a d := by
    have e1 : ∀ a b c, ∑ d, (if d = a then k c b else 0) * (g b a * g d c) = k c b * (g b a * g a c) := by
      intro a b c
      simp
    simp only [e1]
    calc ∑ a, ∑ b, ∑ c, k c b * (g b a * g a c) = ∑ a, ∑ c, ∑ b, k c b * (g b a * g a c) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, k c b * (g b a * g a c) := Finset.sum_comm
      _ = ∑ c, ∑ b, ∑ a, k c b * (g b a * g a c) := Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hU, ← Finset.mul_sum]
  have T3 : ∑ a, ∑ b, ∑ c, ∑ d, (p a b * p c d - p c d * p a b) * (g b a * g d c) =
      ∑ a, ∑ d, k a d * ((n : ℂ) • (if a = d then (2 : ℂ) • (1 : A) else 0) - U a d - U a d) := by
    simp only [hp, sub_mul, Finset.sum_sub_distrib]
    have e : ∀ a d, k a d * ((n : ℂ) • (if a = d then (2 : ℂ) • (1 : A) else 0) - U a d - U a d) =
        k a d * ((n : ℂ) • (if a = d then (2 : ℂ) • (1 : A) else 0) - U a d) - k a d * U a d := by
      intro a d
      rw [mul_sub]
    simp only [e, Finset.sum_sub_distrib]
    rw [← Q1, ← Q2]
  rw [T1, T2, T3] at hs
  apply half_eq
  rw [hs]
  set W : Fin n → Fin n → A := fun a d =>
    (1 / 2 : ℂ) • ∑ e, g d e * g e a - if d = a then ((n : ℂ) / 2) • (1 : A) else 0 with hW
  have hc : ∀ a d, (n : ℂ) • (if a = d then (2 : ℂ) • (1 : A) else 0) - U a d - U a d = -(W a d + W a d + (W a d + W a d)) := by
    intro a d
    by_cases h : a = d
    · subst h
      simp only [hW, hU, if_true]
      module
    · have h' : ¬ d = a := fun e => h e.symm
      simp only [hW, hU, h, h', if_false]
      module
  have hZ : ∑ a, ∑ d, k a d * (W a d + W a d + (W a d + W a d)) =
      ∑ a, ∑ d, k a d * W a d + ∑ a, ∑ d, k a d * W a d + (∑ a, ∑ d, k a d * W a d + ∑ a, ∑ d, k a d * W a d) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hP : ∑ a, ∑ b, (2 : ℂ) • (p a b * p b a) = ∑ a, ∑ b, p a b * p b a + ∑ a, ∑ b, p a b * p b a := by
    simp only [← Finset.smul_sum]
    exact two_smul ℂ _
  simp only [hc, mul_neg, Finset.sum_neg_distrib]
  rw [hZ, hP, two_mul]
  abel
end GlobalTheory.CompanionTheory.DiracK
