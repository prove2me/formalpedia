-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ColF.colHomC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T12:48:40.603755+00:00
-- url     : https://prove2.me/submissions/1d99aa80-de18-4d05-8fe8-820ea9a00f62

import Definitions.hex_6b.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_HomGMonomial
import Definitions.hex_d3.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDChain
import Theorems.hex_6f.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_ColF_sg_hom
import Theorems.hex_c8.hex_7e.Thm_Formalism_MainNotions_ColumnSystems_Pf_ColF_nd_single
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_67.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_ColF_phi_plS
import Theorems.hex_a6.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_H0
import Theorems.hex_da.hex_12.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HS
import Theorems.hex_2d.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_zero
import Theorems.hex_8b.hex_a4.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_colH_zero
import Theorems.hex_7c.hex_06.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_lamS_zero
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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


section
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf.ColF
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
section
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O]
  {β : GlobalTheory X} (j : Fin (numSeg X.TT)) (ka : Fin (2 * segS X.TT j + 1 + 1) → Fin X.m → ℤ)
end
section
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O]
  {β : GlobalTheory X} (j : Fin (numSeg X.TT)) (ka : Fin (2 * segS X.TT j + 1 + 1) → Fin X.m → ℤ)
  {vecc : Fin (2 * segS X.TT j + 1) → Bool} {B : Fin (2 * segS X.TT j + 1) → ℕ}
private theorem colH_mono_of_forall_le {n : ℕ} {u v : Fin n → ℤ} (huv : ∀ b, u b ≤ v b) (c : ℤ) :
    colH u c ≤ colH v c := by
  unfold colH
  apply Finset.card_le_card
  intro b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact le_trans hb (huv b)
private theorem colH_eq_zero_of_forall_lt {n : ℕ} {u : Fin n → ℤ} (c : ℤ) (hu : ∀ b, u b < c) : colH u c = 0 := by
  unfold colH
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _
  exact not_le.mpr (hu b)
private theorem PH_ka_le_nu {N K : ℕ} {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ}
    {nu : ℕ → ℤ} (h : PH vecc B ka nu) : ∀ (i : Fin (N + 1)) (b : Fin K), ka i b ≤ nu i := by
  intro i
  induction i using Fin.induction with
  | zero =>
    intro b
    rw [h.ka0]
    simp [h.nu0]
  | succ a ih =>
    intro b
    have hm := h.numono a
    have hs := h.kastep a
    rw [Fin.val_succ]
    by_cases hv : vecc a = true
    · exact h.C a hv b
    · rw [if_neg hv] at hs
      have h1 := hs.1 b
      have h2 := ih b
      rw [Fin.coe_castSucc] at h2
      omega
private theorem colH_muP_zero_castSucc_and_succ_of_PH {N K : ℕ} {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ}
    {nu : ℕ → ℤ} (h : PH vecc B ka nu) (c : ℤ) :
    colH (muP nu ka (0 : Fin (N + 1)).castSucc) c = (if c ≤ nu 0 then 1 else 0) + (if c ≤ 0 then K else 0) ∧
    colH (muP nu ka (0 : Fin (N + 1)).succ) c = (if c ≤ nu 1 then 1 else 0) + (if c ≤ 0 then K else 0) := by
  constructor
  · rw [Fin.castSucc_zero]
    exact H0 nu ka c
  · rw [HS, h.ka0, colH_zero]
    simp
private theorem colH_muP_succ_castSucc_and_succ_succ {N K : ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ} (c : ℤ) (a : Fin N) :
    colH (muP nu ka a.succ.castSucc) c = (if c ≤ nu (↑a + 1) then 1 else 0) + colH (ka a.castSucc) c ∧
    colH (muP nu ka a.succ.succ) c = (if c ≤ nu (↑a + 1 + 1) then 1 else 0) + colH (ka a.succ) c := by
  constructor
  · rw [← Fin.succ_castSucc, HS]
    simp
  · rw [HS]
    simp
private theorem colH_ka_eq_zero_of_PH_of_nu_lt {N K : ℕ} {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ}
    {nu : ℕ → ℤ} (h : PH vecc B ka nu) (c : ℤ) (a : Fin N) (hc : nu (↑a + 1) < c) :
    (vecc a = true → colH (ka a.castSucc) c = 0 ∧ colH (ka a.succ) c = 0) ∧
    (vecc a = false → colH (ka a.castSucc) c = 0) := by
  have hI := PH_ka_le_nu h
  have hm := h.numono ↑a
  constructor
  · intro hv
    have hs := h.kastep a
    rw [if_pos hv] at hs
    constructor
    · apply colH_eq_zero_of_forall_lt c
      intro b
      have h1 := hs.1 b
      have h2 := h.C a hv b
      omega
    · apply colH_eq_zero_of_forall_lt c
      intro b
      have h2 := h.C a hv b
      omega
  · intro _
    apply colH_eq_zero_of_forall_lt c
    intro b
    have h1 := hI a.castSucc b
    rw [Fin.coe_castSucc] at h1
    omega
private theorem colH_ka_le_by_vecc_of_PH {N K : ℕ} {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ}
    {nu : ℕ → ℤ} (h : PH vecc B ka nu) (c : ℤ) (a : Fin N) :
    (vecc a = true → colH (ka a.castSucc) c ≤ colH (ka a.succ) c) ∧
    (vecc a = false → colH (ka a.succ) c ≤ colH (ka a.castSucc) c ∧ nu (↑a + 1 + 1) = nu (↑a + 1)) := by
  have hs := h.kastep a
  constructor
  · intro hv
    rw [if_pos hv] at hs
    exact colH_mono_of_forall_le hs.1 c
  · intro hv
    rw [if_neg (by simp [hv])] at hs
    exact ⟨colH_mono_of_forall_le hs.1 c, h.nucov a hv⟩
private theorem wN_phiS_castAdd_zero_eq_ite_lamS (X : Loc) (j : Fin (numSeg X.TT)) (t : Fin (2 * segS X.TT j + 1 + 1)) :
    wN X (Formalism.MainNotions.ColumnSystems.Pf.phiS X j (t, Fin.castAdd X.m 0)) = if (lamS X j t).2 = false then 1 else 0 := by
  simp [wN, Formalism.MainNotions.ColumnSystems.Pf.phiS]
private theorem wN_phiS_succ_natAdd_eq_ite_lamS (X : Loc) (j : Fin (numSeg X.TT)) (a : Fin (2 * segS X.TT j + 1)) (b : Fin X.m) :
    wN X (Formalism.MainNotions.ColumnSystems.Pf.phiS X j (a.succ, Fin.natAdd 1 b)) = if (lamS X j a.succ).2 = true then 1 else 0 := by
  simp [wN, Formalism.MainNotions.ColumnSystems.Pf.phiS]
end
end Formalism.MainNotions.ColumnSystems.Pf.ColF
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.ColF
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O]
  {β : GlobalTheory X} (j : Fin (numSeg X.TT)) (ka : Fin (2 * segS X.TT j + 1 + 1) → Fin X.m → ℤ)
  {vecc : Fin (2 * segS X.TT j + 1) → Bool} {B : Fin (2 * segS X.TT j + 1) → ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf.ColF
theorem _root_.solution (h : PH vecc B ka (nuS C0 CE1 CE2 mu X β j)) (hvec : ∀ a, vecc a = (lamS X j a.succ).2) (c : ℤ)
    (J : Finset (Fin X.m)) :
    HomW (ndHom X) (oCS C0 CE1 CE2 mu X β j ka c)
      ((monomial (plS C0 CE1 CE2 mu X β j c) 1 : RHH O X) *
        ioD O C0 CE1 CE2 mu X β j (rename (chainEmb _ X.m _) (Kcol (KK O) ka c (2 * segS X.TT j + 1) J))) := by
  have hg := sg_hom (C0 := C0) (CE1 := CE1) (CE2 := CE2) (mu := mu) (β := β) (O := O) j ka (ndHom X)
    (fun a => if vecc a = true then 1 else 0)
    (fun a b => by rw [nd_single, wN_phiS_succ_natAdd_eq_ite_lamS, ← hvec a]) c J
  have hD : ndHom X (plS C0 CE1 CE2 mu X β j c) + ∑ a : Fin (2 * segS X.TT j + 1),
      (if colH (ka a.castSucc) c = colH (ka a.succ) c then 0 else PS X j a.succ * (if vecc a = true then 1 else 0)) =
      oCS C0 CE1 CE2 mu X β j ka c := by
    rw [phi_plS]
    simp only [nd_single, wN_phiS_castAdd_zero_eq_ite_lamS]
    unfold oCS oc
    rw [Fin.sum_univ_succ (n := 2 * segS X.TT j + 1), Fin.sum_univ_succ (n := 2 * segS X.TT j + 1),
      add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · have hc := colH_muP_zero_castSucc_and_succ_of_PH h c
      have hm : nuS C0 CE1 CE2 mu X β j 0 ≤ nuS C0 CE1 CE2 mu X β j 1 := h.numono 0
      have h0 := h.nu0
      have hiff : IsCostly (muP (nuS C0 CE1 CE2 mu X β j) ka) c 0 ↔
          ((if c ≤ nuS C0 CE1 CE2 mu X β j 0 then 1 else 0) + (if c ≤ 0 then X.m else 0) <
            (if c ≤ nuS C0 CE1 CE2 mu X β j 1 then 1 else 0) + (if c ≤ 0 then X.m else 0) ∧
            1 ≤ (if c ≤ nuS C0 CE1 CE2 mu X β j 0 then 1 else 0) + (if c ≤ 0 then X.m else 0) ∨
          (if c ≤ nuS C0 CE1 CE2 mu X β j 1 then 1 else 0) + (if c ≤ 0 then X.m else 0) <
            (if c ≤ nuS C0 CE1 CE2 mu X β j 0 then 1 else 0) + (if c ≤ 0 then X.m else 0) ∧
            (if c ≤ nuS C0 CE1 CE2 mu X β j 0 then 1 else 0) + (if c ≤ 0 then X.m else 0) ≤ 1) := by
        unfold IsCostly
        rw [hc.1, hc.2]
      simp only [hiff, lamS_zero, Bool.true_eq_false, ↓reduceIte, mul_zero, ite_self, Fin.val_zero, zero_add]
      split_ifs <;> omega
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hc := colH_muP_succ_castSucc_and_succ_succ (nu := nuS C0 CE1 CE2 mu X β j) (ka := ka) c a
      have hm := h.numono (↑a + 1)
      have h6 := colH_ka_eq_zero_of_PH_of_nu_lt h c a
      have h7 := colH_ka_le_by_vecc_of_PH h c a
      have hiff : IsCostly (muP (nuS C0 CE1 CE2 mu X β j) ka) c a.succ ↔
          ((if c ≤ nuS C0 CE1 CE2 mu X β j (↑a + 1) then 1 else 0) + colH (ka a.castSucc) c <
            (if c ≤ nuS C0 CE1 CE2 mu X β j (↑a + 1 + 1) then 1 else 0) + colH (ka a.succ) c ∧
            1 ≤ (if c ≤ nuS C0 CE1 CE2 mu X β j (↑a + 1) then 1 else 0) + colH (ka a.castSucc) c ∨
          (if c ≤ nuS C0 CE1 CE2 mu X β j (↑a + 1 + 1) then 1 else 0) + colH (ka a.succ) c <
            (if c ≤ nuS C0 CE1 CE2 mu X β j (↑a + 1) then 1 else 0) + colH (ka a.castSucc) c ∧
            (if c ≤ nuS C0 CE1 CE2 mu X β j (↑a + 1) then 1 else 0) + colH (ka a.castSucc) c ≤ 1) := by
        unfold IsCostly
        rw [hc.1, hc.2]
      simp only [hiff, ← hvec a, Fin.val_succ]
      by_cases hv : vecc a = true
      · have hAB := h7.1 hv
        simp only [hv, Bool.true_eq_false, ↓reduceIte, mul_zero, mul_one, ite_self]
        by_cases hcn : nuS C0 CE1 CE2 mu X β j (↑a + 1) < c
        · obtain ⟨z1, z2⟩ := (h6 hcn).1 hv
          split_ifs <;> omega
        · split_ifs <;> omega
      · have hv' : vecc a = false := by simpa using hv
        obtain ⟨hBA, hnu⟩ := h7.2 hv'
        simp only [hv', Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one]
        by_cases hcn : nuS C0 CE1 CE2 mu X β j (↑a + 1) < c
        · have z1 := (h6 hcn).2 hv'
          split_ifs <;> omega
        · split_ifs <;> omega
  rw [hD] at hg
  exact hg
end Formalism.MainNotions.ColumnSystems.Pf.ColF
