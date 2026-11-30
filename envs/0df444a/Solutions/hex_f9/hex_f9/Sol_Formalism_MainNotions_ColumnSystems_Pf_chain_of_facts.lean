-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.chain_of_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:17:28.328735+00:00
-- url     : https://prove2.me/submissions/c78f8177-1328-408d-be7e-dcfd83cce336

import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Theorems.hex_75.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_strip_cons
import Theorems.hex_a0.hex_69.Thm_Formalism_MainNotions_ColumnSystems_Pf_fstOf_odd
import Theorems.hex_8b.hex_4d.Thm_Formalism_MainNotions_ColumnSystems_Pf_fstOf_even
import Theorems.hex_f0.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_muOf_succ
import Theorems.hex_9f.hex_8a.Thm_Formalism_MainNotions_ColumnSystems_Pf_kLetters_deg_odd
import Theorems.hex_4f.hex_39.Thm_Formalism_MainNotions_ColumnSystems_Pf_kLetters_deg_even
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {s r : ℕ} {A0 : ℤ} {A C : Fin s → ℕ} {cp : ℕ → ℤ} {LLv : ChainLetters (2 * s + 1)}
    {ka : Fin (2 * s + 1 + 1) → Fin r → ℤ} (hF : LevFacts A0 A C cp LLv ka) (hch : IsChain LLv ka) :
    IsChain (kLetters A0.toNat A C) (muOf (fstOf A cp LLv) ka) ∧
      Inter (muOf (fstOf A cp LLv) ka (Fin.last _)) (ka (Fin.last _)) := by
  constructor
  · refine ⟨by unfold muOf; simp, ?_⟩
    rintro ⟨a, ha⟩
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    ·
      have hv : (kLetters A0.toNat A C).vec ⟨0, ha⟩ = true := by simp [kLetters]
      rw [if_pos hv]
      have e0 : muOf (fstOf A cp LLv) ka (Fin.castSucc ⟨0, ha⟩) = 0 := by unfold muOf; simp
      have e1 : muOf (fstOf A cp LLv) ka (Fin.succ ⟨0, ha⟩) = Fin.cons A0 0 := by
        unfold muOf
        simp only [Fin.succ_mk, Nat.zero_add]
        rw [if_neg (by omega)]
        have := fstOf_odd A cp LLv 0
        simp only [Nat.mul_zero, Nat.zero_add] at this
        rw [this, hF.c0]
        congr 1
        exact hch.1
      have hdeg : (kLetters A0.toNat A C).deg ⟨0, ha⟩ = A0.toNat := by simp [kLetters]
      rw [e0, e1, hdeg]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun c => ?_) i
        · simpa using hF.A0nn
        · simp
      · intro i j
        refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; simp at hij
        · intro _; simp
      · rw [Fin.sum_univ_succ]
        simp [Int.toNat_of_nonneg hF.A0nn]
    · rcases Nat.even_or_odd' a with ⟨i, rfl | rfl⟩
      ·
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        have hi : i' < s := by omega
        have hv : (kLetters A0.toNat A C).vec ⟨2 * (i' + 1), ha⟩ = false := by
          simp [kLetters]
        rw [if_neg (by rw [hv]; simp)]
        have hst := hch.2 ⟨2 * i' + 1, by omega⟩
        rw [if_neg (by rw [hF.vecv]; simp)] at hst
        have e0 : muOf (fstOf A cp LLv) ka (Fin.castSucc ⟨2 * (i' + 1), ha⟩) =
            Fin.cons (cp i' + A ⟨i', hi⟩ - LLv.deg ⟨2 * i', by omega⟩) (ka (Fin.castSucc ⟨2 * i' + 1, by omega⟩)) := by
          have h := muOf_succ (fstOf A cp LLv) ka (2 * i' + 1) (by omega)
          rw [show fstOf A cp LLv (2 * i' + 1 + 1) = _ from fstOf_even A cp LLv ⟨i', hi⟩] at h
          exact h
        have e1 : muOf (fstOf A cp LLv) ka (Fin.succ ⟨2 * (i' + 1), ha⟩) =
            Fin.cons (cp (i' + 1)) (ka (Fin.succ ⟨2 * i' + 1, by omega⟩)) := by
          have h := muOf_succ (fstOf A cp LLv) ka (2 * (i' + 1)) (by omega)
          rw [fstOf_odd A cp LLv (i' + 1)] at h
          exact h
        have hdeg : (kLetters A0.toNat A C).deg ⟨2 * (i' + 1), ha⟩ = C ⟨i', hi⟩ :=
          kLetters_deg_even A0.toNat A C ⟨i', hi⟩
        rw [e0, e1, hdeg]
        exact strip_cons hst (hF.hc ⟨i', hi⟩) (fun c hc => hF.hd ⟨i', hi⟩ c hc) (hF.he ⟨i', hi⟩)
      ·
        have hi : i < s := by omega
        have hv : (kLetters A0.toNat A C).vec ⟨2 * i + 1, ha⟩ = true := by
          simp [kLetters]
        rw [if_pos hv]
        have hst := hch.2 ⟨2 * i, by omega⟩
        rw [if_pos (by rw [hF.vecv]; simp)] at hst
        have e0 : muOf (fstOf A cp LLv) ka (Fin.castSucc ⟨2 * i + 1, ha⟩) =
            Fin.cons (cp i) (ka (Fin.castSucc ⟨2 * i, by omega⟩)) := by
          have h := muOf_succ (fstOf A cp LLv) ka (2 * i) (by omega)
          rw [fstOf_odd A cp LLv i] at h
          exact h
        have e1 : muOf (fstOf A cp LLv) ka (Fin.succ ⟨2 * i + 1, ha⟩) =
            Fin.cons (cp i + A ⟨i, hi⟩ - LLv.deg ⟨2 * i, by omega⟩) (ka (Fin.succ ⟨2 * i, by omega⟩)) := by
          have h := muOf_succ (fstOf A cp LLv) ka (2 * i + 1) (by omega)
          rw [show fstOf A cp LLv (2 * i + 1 + 1) = _ from fstOf_even A cp LLv ⟨i, hi⟩] at h
          exact h
        have hdeg : (kLetters A0.toNat A C).deg ⟨2 * i + 1, ha⟩ = A ⟨i, hi⟩ :=
          kLetters_deg_odd A0.toNat A C ⟨i, hi⟩
        rw [e0, e1, hdeg]
        refine strip_cons hst (by have := hF.hw ⟨i, hi⟩; linarith) (fun c hc => hF.hb ⟨i, hi⟩ c hc) (by ring)
  ·
    have hst := hch.2 (Fin.last (2 * s))
    rw [if_pos (by rw [hF.vecv]; simp)] at hst
    have e1 : muOf (fstOf A cp LLv) ka (Fin.last (2 * s + 1)) =
        Fin.cons (cp s) (ka (Fin.castSucc (Fin.last (2 * s)))) := by
      have h := muOf_succ (fstOf A cp LLv) ka (2 * s) (by omega)
      rw [fstOf_odd A cp LLv s] at h
      exact h
    rw [Fin.succ_last] at hst
    rw [e1]
    intro i
    constructor
    · simp only [Fin.cons_succ]
      exact hst.1 i
    · rcases Nat.eq_zero_or_pos i.val with h0 | hp
      · have : i.castSucc = 0 := Fin.ext (by simp [h0])
        rw [this, Fin.cons_zero]
        exact hF.hf i h0
      · have : i.castSucc = Fin.succ ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [this, Fin.cons_succ]
        exact hst.2.1 ⟨i.val - 1, by omega⟩ i (by simp; omega)
end Formalism.MainNotions.ColumnSystems.Pf
