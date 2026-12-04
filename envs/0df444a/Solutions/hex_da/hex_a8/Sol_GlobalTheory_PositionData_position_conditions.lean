-- Prove2me | solution 1 for GlobalTheory.PositionData.position_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:41:25.475638+00:00
-- url     : https://prove2.me/submissions/1edc56d9-a682-42cf-9dd5-8ab61e5a94d8

import Mathlib
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_39.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemIntPts
import Definitions.hex_7f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpPositionConditionsAtLetter
import Theorems.hex_92.hex_a5.Thm_P2M_GlobalTheory_PositionData_mnLo_le_zero__529ddbe9a898
import Theorems.hex_be.hex_30.Thm_P2M_GlobalTheory_PositionData_mnLo_le__de05c2af84df
import Theorems.hex_82.hex_7b.Thm_P2M_GlobalTheory_PositionData_le_mxLo__7a8daa777c05
import Theorems.hex_bc.hex_41.Thm_GlobalTheory_PositionData_le_mxLo_of_mem
import Theorems.hex_29.hex_ab.Thm_GlobalTheory_PositionData_mxLo_cases
import Theorems.hex_5b.hex_55.Thm_GlobalTheory_PositionData_mnLo_cases
import Theorems.hex_1f.hex_d8.Thm_P2M_GlobalTheory_PositionData_mnAll_le_zero__5fb67a131524
import Theorems.hex_88.hex_44.Thm_P2M_GlobalTheory_PositionData_mnAll_le__cde395951168
import Theorems.hex_41.hex_6b.Thm_P2M_GlobalTheory_PositionData_le_mxAll__5ed8326a5d5c
import Theorems.hex_8a.hex_3d.Thm_GlobalTheory_PositionData_le_mxAll_of_mem
import Theorems.hex_90.hex_ce.Thm_GlobalTheory_PositionData_far_from_block
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Classical
open GlobalTheory GlobalTheory.PositionData
namespace GlobalTheory.PositionData
theorem _root_.solution : ∀ (l t : ℕ) (up : Bool) (Fl Fc : Finset ℤ) (η S B W0 : ℝ) (sgP σ : ℤ),
    1 ≤ t → (t : ℝ) ≤ η → 0 ≤ B → 0 ≤ S →
    (∀ z ∈ Fl, |(z : ℝ) - ((t : ℝ) - 1) / 2| ≤ η ∧ 2 * B + (t : ℝ) / 2 + 3 ≤ |(z : ℝ) - ((t : ℝ) - 1) / 2|) →
    (∀ z ∈ Fc, W0 ≤ (if up then (z : ℝ) - ((t : ℝ) - 1) / 2 else ((t : ℝ) - 1) / 2 - z) ∧
      (if up then (z : ℝ) - ((t : ℝ) - 1) / 2 else ((t : ℝ) - 1) / 2 - z) ≤ W0 + S + η + 1) →
    2 * B + (t : ℝ) / 2 + 3 ≤ W0 →
    (∀ n : ℤ, W0 + (-η - 2 * (sgP : ℝ) - 3) ≤ (n : ℝ) → (n : ℝ) ≤ W0 + (S + η + η + 2 * (sgP : ℝ) + 4) →
      ¬ (l : ℤ) ∣ n) →
    (σ : ℝ) ≤ 2 * B → σ ≤ sgP → 2 * η + 8 * B + 7 < (l : ℝ) →
    (∀ u ∈ GlobalTheory.PositionData.US up Fl Fc, 1 ≤ u ∧ u ≤ (GlobalTheory.PositionData.hS up t Fl Fc : ℤ) - 1) ∧
    1 ≤ GlobalTheory.PositionData.wS up Fl Fc ∧
    (GlobalTheory.PositionData.wS up Fl Fc : ℤ) + t - 1 ≤ (GlobalTheory.PositionData.hS up t Fl Fc : ℤ) - 1 ∧
    (up = true → (GlobalTheory.PositionData.wS up Fl Fc : ℤ) + t - 1 ≤ GlobalTheory.PositionData.etaS t Fl) ∧
    (up = false → (GlobalTheory.PositionData.hS up t Fl Fc : ℤ) - GlobalTheory.PositionData.etaS t Fl ≤ GlobalTheory.PositionData.wS up Fl Fc) ∧
    (GlobalTheory.PositionData.etaS t Fl : ℤ) + 4 * σ + 6 < l ∧
    (∀ x ∈ Formalism.MainNotions.tableLineDegreeTwo.lows up (GlobalTheory.PositionData.hS up t Fl Fc) (GlobalTheory.PositionData.etaS t Fl) (GlobalTheory.PositionData.US up Fl Fc),
      ∀ y ∈ Formalism.WachCohomologyFacts.Top.GlobalTheory (GlobalTheory.PositionData.wS up Fl Fc) t, σ + 2 < |x - y|) ∧
    Formalism.WachCohomologyFacts.V2.ResidueAvoidance l up (GlobalTheory.PositionData.hS up t Fl Fc) (GlobalTheory.PositionData.etaS t Fl) σ (GlobalTheory.PositionData.US up Fl Fc) := by
  intro l t up Fl Fc η S B W0 sgP σ ht htη hB hS0 hFl hFc hW0 hn hσB hσs hl
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hσs' : (σ : ℝ) ≤ sgP := by exact_mod_cast hσs
  have hmx0 := le_mxLo' t Fl
  have hmn0 := mnLo_le_zero' Fl
  have hmx : (mxLo t Fl : ℝ) ≤ ((t : ℝ) - 1) / 2 + η := by
    rcases mxLo_cases t Fl with h | h
    · rw [h]; push_cast; linarith
    · have := (hFl _ h).1; rw [abs_le] at this; linarith
  have hmn : ((t : ℝ) - 1) / 2 - η ≤ (mnLo Fl : ℝ) := by
    rcases mnLo_cases Fl with h | h
    · rw [h]; push_cast; linarith
    · have := (hFl _ h).1; rw [abs_le] at this; linarith
  have hηS : (etaS t Fl : ℤ) = mxLo t Fl - mnLo Fl + 1 := by
    unfold etaS; rw [Int.toNat_of_nonneg]; omega

  have hfar : ∀ z ∈ Fl ∪ Fc, 2 * B + (t : ℝ) / 2 + 3 ≤ |(z : ℝ) - ((t : ℝ) - 1) / 2| := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (hFl z h).2
    · have := (hFc z h).1
      cases up
      · simp only [Bool.false_eq_true, if_false] at this
        rw [abs_sub_comm]; exact le_trans hW0 (le_trans this (le_abs_self _))
      · simp only [if_true] at this
        exact le_trans hW0 (le_trans this (le_abs_self _))
  have hT1 : (etaS t Fl : ℤ) + 4 * σ + 6 < l := by
    have : ((etaS t Fl : ℤ) : ℝ) + 4 * σ + 6 < l := by
      rw [hηS]; push_cast; linarith
    exact_mod_cast this
  have hT2 : ∀ x ∈ US up Fl Fc, ∀ y ∈ Formalism.WachCohomologyFacts.Top.GlobalTheory (wS up Fl Fc) t, σ + 2 < |x - y| := by
    intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    rw [Formalism.WachCohomologyFacts.Top.GlobalTheory, Finset.mem_Icc] at hy
    have := far_from_block z (y - wS up Fl Fc) σ t B (by omega) (by omega) hσB
      (hfar z (Finset.mem_val.mp hz))
    have e : z + (wS up Fl Fc : ℤ) - y = z - (y - wS up Fl Fc) := by ring
    rw [e]; exact this
  have hT2' : ∀ x ∈ Formalism.MainNotions.tableLineDegreeTwo.lows up (hS up t Fl Fc) (etaS t Fl) (US up Fl Fc),
      ∀ y ∈ Formalism.WachCohomologyFacts.Top.GlobalTheory (wS up Fl Fc) t, σ + 2 < |x - y| := by
    intro x hx
    exact hT2 x (Multiset.mem_filter.mp hx).1
  cases up
  ·
    have hmA0 := mnAll_le_zero' Fl Fc
    have hw : (wS false Fl Fc : ℤ) = 1 - mnAll Fl Fc := by
      simp only [wS, Bool.false_eq_true, if_false]; rw [Int.toNat_of_nonneg]; omega
    have hh : (hS false t Fl Fc : ℤ) = mxLo t Fl + (1 - mnAll Fl Fc) + 1 := by
      simp only [hS, Bool.false_eq_true, if_false]; rw [Int.toNat_of_nonneg] <;> omega
    have hcl : ∀ z ∈ Fc, ((z : ℝ)) ≤ ((t : ℝ) - 1) / 2 - W0 ∧
        ((t : ℝ) - 1) / 2 - (W0 + S + η + 1) ≤ z := by
      intro z hz
      have := hFc z hz
      simp only [Bool.false_eq_true, if_false] at this
      constructor <;> linarith [this.1, this.2]
    refine ⟨?_, by omega, by omega, by simp, fun _ => by omega, hT1, hT2', ?_⟩
    · intro u hu
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hu
      have hz' := Finset.mem_val.mp hz
      have h1 := mnAll_le' Fl Fc hz'
      have h2 : z ≤ mxLo t Fl := by
        rcases Finset.mem_union.mp hz' with h | h
        · exact le_mxLo_of_mem t Fl h
        · have := (hcl z h).1
          have : (z : ℝ) < ((t : ℤ) - 1 : ℤ) := by push_cast; linarith
          have : z < (t : ℤ) - 1 := by exact_mod_cast this
          omega
      omega
    · intro x hx m hm1 hm2
      rcases Multiset.mem_filter.mp hx with ⟨hxU, hxW⟩
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hxU
      have hz' := Finset.mem_val.mp hz
      simp only [Formalism.WachCohomologyFacts.V2.InWinN, Bool.false_eq_true, if_false] at hxW
      have hzc : z ∈ Fc := by
        rcases Finset.mem_union.mp hz' with h | h
        · exfalso; apply hxW
          have := mnLo_le' Fl h; have := le_mxLo_of_mem t Fl h
          constructor <;> omega
        · exact h
      simp only [Bool.false_eq_true, if_false]
      intro heq
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub m _ l).mp heq.symm
      rw [hηS] at hm2
      have e : (hS false t Fl Fc : ℤ) - (z + (wS false Fl Fc : ℤ)) = mxLo t Fl + 1 - z := by
        rw [hh, hw]; ring
      rw [e] at hd
      have hm1r : (-2 * σ - 2 : ℝ) ≤ m := by exact_mod_cast hm1
      have hm2r : (m : ℝ) ≤ (mxLo t Fl : ℝ) - mnLo Fl + 1 + 2 * σ + 3 := by exact_mod_cast hm2
      have hzc' := hcl z hzc
      apply hn (mxLo t Fl + 1 - z - m)
      · push_cast; linarith
      · push_cast; linarith
      · exact hd
  ·
    have hw : (wS true Fl Fc : ℤ) = 1 - mnLo Fl := by
      simp only [wS, if_true]; rw [Int.toNat_of_nonneg]; omega
    have hmA := le_mxAll' t Fl Fc
    have hh : (hS true t Fl Fc : ℤ) = mxAll t Fl Fc + (1 - mnLo Fl) + 1 := by
      simp only [hS, if_true]; rw [hw, Int.toNat_of_nonneg]; omega
    have hcl : ∀ z ∈ Fc, ((t : ℝ) - 1) / 2 + W0 ≤ z ∧
        (z : ℝ) ≤ ((t : ℝ) - 1) / 2 + (W0 + S + η + 1) := by
      intro z hz
      have := hFc z hz
      simp only [if_true] at this
      constructor <;> linarith [this.1, this.2]
    refine ⟨?_, by omega, by omega, fun _ => by omega, by simp, hT1, hT2', ?_⟩
    · intro u hu
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hu
      have hz' := Finset.mem_val.mp hz
      have h2 := le_mxAll_of_mem t Fl Fc hz'
      have h1 : mnLo Fl ≤ z := by
        rcases Finset.mem_union.mp hz' with h | h
        · exact mnLo_le' Fl h
        · have := (hcl z h).1
          have : (0 : ℝ) < z := by linarith
          have : 0 < z := by exact_mod_cast this
          omega
      omega
    · intro x hx m hm1 hm2
      rcases Multiset.mem_filter.mp hx with ⟨hxU, hxW⟩
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hxU
      have hz' := Finset.mem_val.mp hz
      simp only [Formalism.WachCohomologyFacts.V2.InWinN, if_true] at hxW
      have hzc : z ∈ Fc := by
        rcases Finset.mem_union.mp hz' with h | h
        · exfalso; apply hxW
          have := mnLo_le' Fl h; have := le_mxLo_of_mem t Fl h
          constructor <;> omega
        · exact h
      simp only [if_true]
      intro heq
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub m _ l).mp heq.symm
      rw [hηS] at hm2
      rw [hw] at hd
      have hm1r : (-2 * σ - 2 : ℝ) ≤ m := by exact_mod_cast hm1
      have hm2r : (m : ℝ) ≤ (mxLo t Fl : ℝ) - mnLo Fl + 1 + 2 * σ + 3 := by exact_mod_cast hm2
      have hzc' := hcl z hzc
      apply hn (z + (1 - mnLo Fl) - m)
      · push_cast; linarith
      · push_cast; linarith
      · exact hd
end GlobalTheory.PositionData
