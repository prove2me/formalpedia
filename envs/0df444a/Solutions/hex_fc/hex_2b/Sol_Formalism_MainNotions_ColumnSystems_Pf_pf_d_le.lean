-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pf_d_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:43.117445+00:00
-- url     : https://prove2.me/submissions/81d0b3c3-4e7b-4085-8e8f-754b4861ab8b

import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
import Theorems.hex_23.hex_c1.Thm_Formalism_MainNotions_ColumnSystems_Pf_pf_tele
import Theorems.hex_e5.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_pf_mass
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c1.hex_fb.Thm_Formalism_MainNotions_ColumnSystems_Pf_finPos_eq
import Theorems.hex_d3.hex_ec.Thm_Formalism_MainNotions_ColumnSystems_Pf_pc_shape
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
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
variable {s r : ℕ} {A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h : IsPair A Ai Ci mu lam) (hr : s + 1 ≤ r) :
    pairD mu lam ≤ pairC mu s + ∑ i, (Ci i : ℤ) - ∑ i : Fin s, pairN (s := s) lam i := by
  obtain ⟨hch, hint⟩ := h
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 + s := ⟨r - 1 - s, by omega⟩
  set ka : Fin (q + 1 + s) → ℤ := fun t => mu (Fin.last _) t.succ with hka
  let L : ℕ → ℤ := fun t => if h : t < q + 1 + s then lam ⟨t, h⟩ else 0
  let K : ℕ → ℤ := fun t => if h : t < q + 1 + s then ka ⟨t, h⟩ else 0
  have hlast : (Fin.last (2 * s + 1) : Fin (2 * s + 1 + 1)) = ⟨2 * s + 1, by omega⟩ := rfl
  have hD : pairD mu lam = ∑ t ∈ range (q + 1 + s), (L t - K t) := by
    unfold pairD pairTail
    rw [finPos_eq (2 * s + 1) (2 * s + 1) (by omega), ← Finset.sum_sub_distrib]
    rw [← Fin.sum_univ_eq_sum_range (fun t => L t - K t)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [L, K, dif_pos t.2, hka, hlast]
  have hmass := pf_mass hch s le_rfl
  have hmass' : pfMass ka ≤ ∑ i, (Ci i : ℤ) := by
    have e : ∀ x : Fin s, (if x.val < s then (Ci x : ℤ) else 0) = Ci x := fun x => if_pos x.2
    rw [Finset.sum_congr rfl fun x _ => e x] at hmass
    exact hmass
  rw [hD, Finset.sum_range_add]

  have hup : ∑ t ∈ range (q + 1), (L t - K t) ≤ L 0 - K q := pf_tele L K q fun t ht => by
    simp only [L, K, dif_pos (show t + 1 < q + 1 + s by omega), dif_pos (show t < q + 1 + s by omega), hka]
    have := (hint ⟨t + 1, by omega⟩).2
    have e : (⟨t + 1, by omega⟩ : Fin (q + 1 + s)).castSucc = (⟨t, by omega⟩ : Fin (q + 1 + s)).succ := Fin.ext rfl
    rw [e] at this
    exact this
  have hL0 : L 0 ≤ pairC mu s := by
    simp only [L, dif_pos (show 0 < q + 1 + s by omega)]
    have := (hint ⟨0, by omega⟩).2
    unfold pairC
    rw [finPos_eq (2 * s + 1) (2 * s + 1) (by omega)]
    exact this
  have hKq : 0 ≤ K q := by
    simp only [K, dif_pos (show q < q + 1 + s by omega), hka]
    have hM : ∀ i, Ai i ≤ ∑ i, Ai i + ∑ i, Ci i := fun i =>
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_right _ _)
    have hM' : ∀ i, Ci i ≤ ∑ i, Ai i + ∑ i, Ci i := fun i =>
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_left _ _)
    have := (pc_shape hM hM' hch (Fin.last _) (⟨q, by omega⟩ : Fin (q + 1 + s)).succ).2.1
    apply this
    simp only [Fin.val_succ, Fin.val_last, pcL]
    omega

  have hlowL : ∑ x ∈ range s, L (q + 1 + x) = -∑ i : Fin s, pairN (s := s) lam i := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => L (q + 1 + x)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold pairN
    have e : q + 1 + s - s + i.val = q + 1 + i.val := by omega
    simp only [L, e, neg_neg]
  have hlowK : -∑ x ∈ range s, K (q + 1 + x) ≤ pfMass ka := by
    have h1 : -∑ x ∈ range s, K (q + 1 + x) ≤ ∑ x ∈ range s, max 0 (-(K (q + 1 + x))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun x _ => le_max_right _ _
    have h2 : ∑ t ∈ range (q + 1 + s), max 0 (-(K t)) = pfMass ka := by
      unfold pfMass
      rw [← Fin.sum_univ_eq_sum_range (fun t => max 0 (-(K t)))]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [K, dif_pos t.2]
    have h3 : ∑ x ∈ range s, max 0 (-(K (q + 1 + x))) ≤ ∑ t ∈ range (q + 1 + s), max 0 (-(K t)) := by
      rw [Finset.sum_range_add]
      have : 0 ≤ ∑ t ∈ range (q + 1), max 0 (-(K t)) := Finset.sum_nonneg fun _ _ => le_max_left _ _
      linarith
    linarith
  have hsplit : ∑ x ∈ range s, (L (q + 1 + x) - K (q + 1 + x)) =
      ∑ x ∈ range s, L (q + 1 + x) - ∑ x ∈ range s, K (q + 1 + x) := Finset.sum_sub_distrib _ _
  rw [hsplit, hlowL]
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
