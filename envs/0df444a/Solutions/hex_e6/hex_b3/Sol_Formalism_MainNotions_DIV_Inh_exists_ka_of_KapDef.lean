-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.exists_ka_of_KapDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:53.810906+00:00
-- url     : https://prove2.me/submissions/c662c444-01cc-4514-ab2c-aa9ea14de29e

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
import Theorems.hex_bc.hex_3b.Thm_Formalism_MainNotions_DIV_Inh_aPlusQ_anti
import Theorems.hex_e0.hex_9e.Thm_Formalism_MainNotions_DIV_Inh_aMinusQ_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) (hK : DV.KapDef D) (n : ℕ) (hn : Even n) :
    ∃ ka : ∀ j, WeightFamilies.Wt D j,
      (∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ i, ((ka j).aP τ i : ℤ) = D.what₂.kaBig j τ i) ∧
      (∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ c, ((ka j).aM τ c : ℤ) = -D.what₂.kaSmall j τ (Fin.rev c)) ∧
      ∀ j, (ka j).n = n := by
  have hk3 := D.R.m_add_three_le_k
  have hm2 := D.R.two_le_m
  have hKbig : ∀ j (h : 1 ≤ j ∧ j ≤ D.R.m) τ (i : Fin (D.R.sigW j).1),
      (D.what₂.kaBig j τ i : ℚ) = DV.aPlusQ D j τ i := fun j h τ i => (hK j h.1 h.2 τ).1 i
  have hKsmall : ∀ j (h : 1 ≤ j ∧ j ≤ D.R.m) τ (c : Fin (D.R.sigW j).2),
      (D.what₂.kaSmall j τ c : ℚ) = -DV.aMinusQ D j τ c := fun j h τ c => (hK j h.1 h.2 τ).2 c

  have lastBig : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ, (1 : ℚ) ≤ DV.aPlusQ D j τ (D.R.k + j - 2) := by
    intro j h1 h2 τ
    unfold DV.aPlusQ DV.sigPar DV.eQ
    have c1 : ¬ (D.R.k + j - 2 < D.R.k - 1) := by omega
    have c2 : D.R.k + j - 2 - (D.R.k - 1) < D.R.m := by omega
    rw [dif_neg c1, dif_pos c2, dif_pos (show 1 ≤ j ∧ j ≤ D.R.m from ⟨h1, h2⟩)]
    have e0 : (⟨D.R.k + j - 2 - (D.R.k - 1), c2⟩ : Fin D.R.m) = ⟨j - 1, by omega⟩ :=
      Fin.ext (show D.R.k + j - 2 - (D.R.k - 1) = j - 1 by omega)
    rw [e0]
    have g := (D.hc τ).gap_be ⟨j - 1, by omega⟩
    have hnV : (D.R.nV : ℚ) = D.R.k + D.R.m - 1 + D.R.t := by
      rw [show D.R.nV = D.R.k + D.R.m - 1 + D.R.t from rfl, Nat.cast_add,
        Nat.cast_sub (show 1 ≤ D.R.k + D.R.m by omega)]
      push_cast
      ring
    have hcast : ((D.R.k + j - 2 : ℕ) : ℚ) = D.R.k + j - 2 := by
      rw [Nat.cast_sub (show 2 ≤ D.R.k + j by omega)]
      push_cast
      ring
    rw [hnV, hcast]
    linarith

  have firstSmall : ∀ j, 1 ≤ j → j < D.R.m → ∀ τ, (1 : ℚ) ≤ DV.aMinusQ D j τ 0 := by
    intro j h1 h2 τ
    unfold DV.aMinusQ DV.eQ
    have c0 : j + 0 < D.R.m := by omega
    rw [dif_pos c0, dif_pos (show 1 ≤ j ∧ j ≤ D.R.m from ⟨h1, h2.le⟩)]
    have e0 : (⟨j + 0, c0⟩ : Fin D.R.m) = ⟨j - 1 + 1, by omega⟩ :=
      Fin.ext (show j + 0 = j - 1 + 1 by omega)
    rw [e0]
    have g : ((D.R.t : ℚ) + 3) / 2 ≤ (D.hc τ).b ⟨j - 1 + 1, by omega⟩ - (D.hc τ).e ⟨j - 1, by omega⟩ :=
      (D.hc τ).gap_eb ⟨j - 1, by omega⟩ (show j - 1 + 1 < D.R.m by omega)
    push_cast
    linarith
  have posBig : ∀ j (h : 1 ≤ j ∧ j ≤ D.R.m) τ (i : Fin (D.R.sigW j).1), (0 : ℤ) ≤ D.what₂.kaBig j τ i := by
    intro j h τ i
    have hi := i.2
    have hs : (D.R.sigW j).1 = D.R.k + j - 1 := rfl
    have ha := aPlusQ_anti D j τ (a := (i : ℕ)) (b := D.R.k + j - 2) (by omega) (by omega)
    have l := lastBig j h.1 h.2 τ
    have q : (0 : ℚ) ≤ D.what₂.kaBig j τ i := by rw [hKbig j h τ i]; linarith
    exact_mod_cast q
  have posSmall : ∀ j (h : 1 ≤ j ∧ j ≤ D.R.m) τ (c : Fin (D.R.sigW j).2), (0 : ℤ) ≤ -D.what₂.kaSmall j τ c := by
    intro j h τ c
    have hc := c.2
    have hs : (D.R.sigW j).2 = D.R.m - j := rfl
    have ha := aMinusQ_mono D j τ (a := 0) (b := (c : ℕ)) (Nat.zero_le _) (by omega)
    have l := firstSmall j h.1 (by omega) τ
    have q : (0 : ℚ) ≤ -(D.what₂.kaSmall j τ c : ℚ) := by rw [hKsmall j h τ c]; linarith
    exact_mod_cast q
  have antiBig : ∀ j (h : 1 ≤ j ∧ j ≤ D.R.m) τ,
      Antitone (fun i : Fin (D.R.sigW j).1 => D.what₂.kaBig j τ i) := by
    intro j h τ a b hab
    show D.what₂.kaBig j τ b ≤ D.what₂.kaBig j τ a
    have hb := b.2
    have hs : (D.R.sigW j).1 = D.R.k + j - 1 := rfl
    have ha := aPlusQ_anti D j τ (a := (a : ℕ)) (b := (b : ℕ)) hab (by omega)
    have q : (D.what₂.kaBig j τ b : ℚ) ≤ D.what₂.kaBig j τ a := by
      rw [hKbig j h τ a, hKbig j h τ b]; exact ha
    exact_mod_cast q
  have antiSmall : ∀ j (h : 1 ≤ j ∧ j ≤ D.R.m) τ,
      Antitone (fun c : Fin (D.R.sigW j).2 => -D.what₂.kaSmall j τ (Fin.rev c)) := by
    intro j h τ a b hab
    show -D.what₂.kaSmall j τ (Fin.rev b) ≤ -D.what₂.kaSmall j τ (Fin.rev a)
    have hr : Fin.rev b ≤ Fin.rev a := Fin.rev_le_rev.mpr hab
    have hb := (Fin.rev a).2
    have hs : (D.R.sigW j).2 = D.R.m - j := rfl
    have ha := aMinusQ_mono D j τ (a := ((Fin.rev b : Fin _) : ℕ)) (b := ((Fin.rev a : Fin _) : ℕ)) hr (by omega)
    have q : -(D.what₂.kaSmall j τ (Fin.rev b) : ℚ) ≤ -(D.what₂.kaSmall j τ (Fin.rev a) : ℚ) := by
      rw [hKsmall j h τ (Fin.rev a), hKsmall j h τ (Fin.rev b)]; linarith
    exact_mod_cast q
  refine ⟨fun j => if h : 1 ≤ j ∧ j ≤ D.R.m then
      { aP := fun τ i => (D.what₂.kaBig j τ i).toNat
        aM := fun τ c => (-D.what₂.kaSmall j τ (Fin.rev c)).toNat
        aPlus_antitone := fun τ _ _ hab => Int.toNat_le_toNat (antiBig j h τ hab)
        aM_anti := fun τ _ _ hab => Int.toNat_le_toNat (antiSmall j h τ hab)
        n := n
        n_even := hn }
    else
      { aP := fun _ _ => 0
        aM := fun _ _ => 0
        aPlus_antitone := fun _ => antitone_const
        aM_anti := fun _ => antitone_const
        n := n
        n_even := hn }, ?_, ?_, ?_⟩
  · intro j h1 h2 τ i
    simp only [dif_pos (show 1 ≤ j ∧ j ≤ D.R.m from ⟨h1, h2⟩)]
    exact Int.toNat_of_nonneg (posBig j ⟨h1, h2⟩ τ i)
  · intro j h1 h2 τ c
    simp only [dif_pos (show 1 ≤ j ∧ j ≤ D.R.m from ⟨h1, h2⟩)]
    exact Int.toNat_of_nonneg (posSmall j ⟨h1, h2⟩ τ (Fin.rev c))
  · intro j
    by_cases h : 1 ≤ j ∧ j ≤ D.R.m
    · simp only [dif_pos h]
    · simp only [dif_neg h]
end Formalism.MainNotions.DIV.Inh
