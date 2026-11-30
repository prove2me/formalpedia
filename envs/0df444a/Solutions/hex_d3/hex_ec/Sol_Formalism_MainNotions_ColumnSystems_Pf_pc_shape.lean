-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pc_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:14:54.309913+00:00
-- url     : https://prove2.me/submissions/f2af5199-a8b0-4c53-9770-e6a94a20d585

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
import Theorems.hex_89.hex_5b.Thm_Formalism_MainNotions_ColumnSystems_Pf_pc_strip_le
import Theorems.hex_75.hex_fc.Thm_Formalism_MainNotions_ColumnSystems_Pf_pcU_vec
import Theorems.hex_df.hex_dd.Thm_Formalism_MainNotions_ColumnSystems_Pf_pcU_cov
import Theorems.hex_bf.hex_c2.Thm_Formalism_MainNotions_ColumnSystems_Pf_pcL_vec
import Theorems.hex_e2.hex_22.Thm_Formalism_MainNotions_ColumnSystems_Pf_pcL_cov
import Theorems.hex_61.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_pc_deg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {s r : ℕ} {A : ℕ} {Ai Ci : Fin s → ℕ} {M : ℕ} (hA : ∀ i, Ai i ≤ M) (hC : ∀ i, Ci i ≤ M)
    {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} (h : IsChain (kLetters A Ai Ci) mu) (n : Fin (2 * s + 1 + 1)) :
    ∀ idx : Fin (r + 1), (pcU n.val ≤ idx.val → mu n idx ≤ 0) ∧ (idx.val + pcL n.val < r + 1 → 0 ≤ mu n idx) ∧
      |mu n idx| ≤ (if n.val = 0 then 0 else (A : ℤ)) + n.val * M := by
  have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg _
  have key : ∀ t : ℕ, ∀ ht : t < 2 * s + 1 + 1, ∀ idx : Fin (r + 1),
      (pcU t ≤ idx.val → mu ⟨t, ht⟩ idx ≤ 0) ∧ (idx.val + pcL t < r + 1 → 0 ≤ mu ⟨t, ht⟩ idx) ∧
      |mu ⟨t, ht⟩ idx| ≤ (if t = 0 then 0 else (A : ℤ)) + (t : ℤ) * M := by
    intro t
    induction t with
    | zero =>
      intro ht idx
      have h0 : mu ⟨0, ht⟩ idx = 0 := by
        rw [show (⟨0, ht⟩ : Fin (2 * s + 1 + 1)) = 0 from rfl, h.1]
        rfl
      refine ⟨fun _ => h0.le, fun _ => h0.ge, ?_⟩
      rw [h0]
      simp
    | succ t ih =>
      intro ht idx
      have ht' : t < 2 * s + 1 + 1 := by omega
      have hlet := h.2 ⟨t, by omega⟩
      have hsucc : (⟨t, by omega⟩ : Fin (2 * s + 1)).succ = ⟨t + 1, ht⟩ := rfl
      have hcast : (⟨t, by omega⟩ : Fin (2 * s + 1)).castSucc = ⟨t, ht'⟩ := rfl
      rw [hsucc, hcast] at hlet
      have hdeg := pc_deg (A := A) hA hC (⟨t, by omega⟩ : Fin (2 * s + 1))
      have hdegZ : ((kLetters A Ai Ci).deg ⟨t, by omega⟩ : ℤ) ≤ (if t = 0 then (A : ℤ) else M) := by
        simp only at hdeg
        split_ifs at hdeg ⊢ <;> exact_mod_cast hdeg
      have hdeg0 : (0 : ℤ) ≤ ((kLetters A Ai Ci).deg ⟨t, by omega⟩ : ℤ) := Int.natCast_nonneg _
      have hB : (if t = 0 then 0 else (A : ℤ)) + (t : ℤ) * M + (if t = 0 then (A : ℤ) else M) ≤
          (if t + 1 = 0 then 0 else (A : ℤ)) + ((t + 1 : ℕ) : ℤ) * M := by
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · norm_num <;> linarith
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          push_cast
          nlinarith
      by_cases hv : t = 0 ∨ t % 2 = 1
      · have hvec : (kLetters A Ai Ci).vec ⟨t, by omega⟩ = true := by simp [kLetters, hv]
        rw [if_pos hvec] at hlet
        have hsl := pc_strip_le hlet idx
        obtain ⟨hle, hint, _⟩ := hlet
        refine ⟨fun hi => ?_, fun hi => ?_, ?_⟩
        · rw [pcU_vec hv] at hi
          have hi1 : 1 ≤ idx.val := by omega
          have h1 := hint ⟨idx.val - 1, by omega⟩ idx (by show idx.val - 1 + 1 = idx.val; omega)
          have h2 := (ih ht' ⟨idx.val - 1, by omega⟩).1 (by show pcU t ≤ idx.val - 1; omega)
          linarith
        · rw [pcL_vec hv] at hi
          have h1 := (ih ht' idx).2.1 hi
          have h2 := hle idx
          linarith
        · have h1 := (ih ht' idx).2.2
          have h2 := hle idx
          rw [abs_le] at h1 ⊢
          constructor <;> linarith [h1.1, h1.2]
      · have hvec : (kLetters A Ai Ci).vec ⟨t, by omega⟩ = false := by
          simp only [kLetters, decide_eq_false_iff_not]
          exact hv
        rw [if_neg (by rw [hvec]; decide)] at hlet
        have hsl := pc_strip_le hlet idx
        obtain ⟨hle, hint, _⟩ := hlet
        refine ⟨fun hi => ?_, fun hi => ?_, ?_⟩
        · rw [pcU_cov hv] at hi
          have h1 := (ih ht' idx).1 hi
          have h2 := hle idx
          linarith
        · rw [pcL_cov hv] at hi
          have h1 := hint idx ⟨idx.val + 1, by omega⟩ (by show idx.val + 1 = idx.val + 1; rfl)
          have h2 := (ih ht' ⟨idx.val + 1, by omega⟩).2.1 (by show idx.val + 1 + pcL t < r + 1; omega)
          linarith
        · have h1 := (ih ht' idx).2.2
          have h2 := hle idx
          rw [abs_le] at h1 ⊢
          constructor <;> linarith [h1.1, h1.2]
  exact key n.val n.2
end Formalism.MainNotions.ColumnSystems.Pf
