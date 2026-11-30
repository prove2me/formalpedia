-- Prove2me | solution 1 for GlobalTheory.GaugeAlg.cob_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T00:42:50.280016+00:00
-- url     : https://prove2.me/submissions/e8ee03ee-b726-4fcb-9c18-915ea696b50f

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_56.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoboundaryOfInvariantUnitaryStepConstants
import Theorems.hex_e0.hex_96.Thm_GlobalTheory_GaugeAlg_hn_blk
import Theorems.hex_09.hex_c5.Thm_GlobalTheory_GaugeAlg_hform_blk
import Theorems.hex_f3.hex_62.Thm_GlobalTheory_GaugeAlg_gram_apply
import Theorems.hex_d2.hex_5b.Thm_GlobalTheory_GaugeAlg_Cong_trans
import Theorems.hex_20.hex_6a.Thm_GlobalTheory_GaugeAlg_Cong_symm
import Theorems.hex_3e.hex_69.Thm_GlobalTheory_GaugeAlg_Cong_hn
import Theorems.hex_f8.hex_b5.Thm_GlobalTheory_GaugeAlg_chain
import Theorems.hex_2d.hex_d0.Thm_GlobalTheory_GaugeAlg_pot_succ
import Theorems.hex_27.hex_64.Thm_GlobalTheory_GaugeAlg_exists_blk
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
open GlobalTheory GlobalTheory.GaugeAlg
open Matrix Formalism.UG
variable {E : Type} [Field E] {s : E →+* E} {Γ : Type} [CommGroup Γ]
namespace GlobalTheory.GaugeAlg
theorem _root_.solution [CharZero E] (hs : ∀ x, s (s x) = x) (C : ∀ n : ℕ, E → Matrix (Fin n) (Fin n) E → Γ)
    (h1 : ∀ n a J K, HN s (blk a J) → Cong s J K → C n a J = C n a K)
    (h2 : ∀ n a b a' b' J, HN s (blk a (blk b J)) → HN s (blk a' (blk b' J)) → Bin s a b a' b' →
      C (n + 1) a (blk b J) * C n b J = C (n + 1) a' (blk b' J) * C n b' J) :
    ∃ A : ∀ n : ℕ, Matrix (Fin n) (Fin n) E → Γ, (∀ n J K, HN s J → Cong s J K → A n J = A n K) ∧
      ∀ n J a J', HN s J → Cong s J (blk a J') → A (n + 1) J = C n a J' * A n J' := by
  have step : ∀ n, (∀ a J₁ a' J₂, HN s (blk a J₁) → Cong s (blk a J₁) (blk a' J₂) →
      C n a J₁ * pot s C n J₁ = C n a' J₂ * pot s C n J₂) →
      ∀ J a J', HN s J → Cong s J (blk a J') → pot s C (n + 1) J = C n a J' * pot s C n J' := by
    intro n key J a J' hJ h
    have he := exists_blk hs hJ
    rw [pot_succ C he]
    exact key _ _ _ _ (he.choose_spec.hn hs hJ) (he.choose_spec.symm.trans h)
  have key : ∀ n a J₁ a' J₂, HN s (blk a J₁) → Cong s (blk a J₁) (blk a' J₂) →
      C n a J₁ * pot s C n J₁ = C n a' J₂ * pot s C n J₂ := by
    intro n
    induction n with
    | zero =>
      intro a J₁ a' J₂ hJ h
      obtain rfl : J₁ = J₂ := Subsingleton.elim _ _
      have hJ' := h.hn hs hJ
      have ho : ∀ K : Matrix (Fin 1) (Fin 1) E, HN s K → HN s (blk 1 K) := fun K hK =>
        (hn_blk s _ _).2 ⟨map_one s, one_ne_zero, hK⟩
      have hb : Bin s 1 a 1 a' := by
        obtain ⟨P, -, hP⟩ := h
        have := congrFun (congrFun hP 0) 0
        rw [gram_apply, hform_blk] at this
        exact ⟨1, 0, 0, P 0 0, by simp, by simp, by simp, by simpa [hform] using this⟩
      have := h2 0 1 a 1 a' J₁ (ho _ hJ) (ho _ hJ') hb
      rw [h1 _ 1 _ _ (ho _ hJ) h] at this
      rw [mul_left_cancel this]
    | succ n ih =>
      have adj : ∀ a J₁ a' J₂, HN s (blk a J₁) → HN s (blk a' J₂) → Adj s a J₁ a' J₂ →
          C (n + 1) a J₁ * pot s C (n + 1) J₁ = C (n + 1) a' J₂ * pot s C (n + 1) J₂ := by
        rintro a J₁ a' J₂ g₁ g₂ ⟨b, b', J₀, c₁, c₂, hb⟩
        rw [step n ih J₁ b J₀ ((hn_blk s _ _).1 g₁).2.2 c₁, step n ih J₂ b' J₀ ((hn_blk s _ _).1 g₂).2.2 c₂,
          h1 _ a _ _ g₁ c₁, h1 _ a' _ _ g₂ c₂, ← mul_assoc, ← mul_assoc,
          h2 n a b a' b' J₀ ((c₁.blk a).hn hs g₁) ((c₂.blk a').hn hs g₂) hb]
      intro a J₁ a' J₂ hJ h
      obtain ⟨a'', J₃, c, d₁, d₂⟩ := chain hs hJ h
      rw [adj _ _ _ _ hJ (c.hn hs hJ) d₁, adj _ _ _ _ (h.hn hs hJ) (c.hn hs hJ) d₂]
  refine ⟨pot s C, fun n J K hJ h => ?_, fun n => step n (key n)⟩
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨p, hp⟩ := exists_blk hs hJ
    rw [step n (key n) J _ _ hJ hp, step n (key n) K _ _ (h.hn hs hJ) (h.symm.trans hp)]
end GlobalTheory.GaugeAlg
