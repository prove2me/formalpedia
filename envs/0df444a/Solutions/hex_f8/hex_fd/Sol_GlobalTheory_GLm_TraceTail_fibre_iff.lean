-- Prove2me | solution 1 for GlobalTheory.GLm.TraceTail.fibre_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:49:45.294234+00:00
-- url     : https://prove2.me/submissions/7c7300f2-bf42-42b9-9caa-419f665e74f0

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfIsUniUp
import Theorems.hex_d7.hex_ab.Thm_GlobalTheory_GLm_TraceTail_val_diag1
import Theorems.hex_f2.hex_17.Thm_GlobalTheory_GLm_TraceTail_isUniUp_iff
import Theorems.hex_ba.hex_d3.Thm_GlobalTheory_GLm_TraceTail_entN_tl
import Theorems.hex_86.hex_92.Thm_GlobalTheory_GLm_TraceTail_entN_br
import Theorems.hex_96.hex_ca.Thm_GlobalTheory_GLm_TraceTail_entN_fin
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
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.TraceTail
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.TraceTail
theorem _root_.solution {N k : ℕ} (hk : k < N) (x : Mt g N) (u : Gn g k) :
    (IsUniUp (u : Mt g k) ∧ InR (k + 1) x ∧ tl (k + 1) x = ((diag1 u (k + 1) : Gn g (k + 1)) : Mt g (k + 1))) ↔
      ((IsUniUp x ∧ ∀ a, a < k → entN x a k = 0) ∧ (u : Mt g k) = tl k x) := by
  constructor
  · rintro ⟨hu, ⟨hP, hB⟩, ht⟩
    rw [val_diag1 _ u hu] at ht
    have ht' : ∀ a b (ha : a < k + 1) (hb : b < k + 1), entN x a b =
        if a < k ∧ b < k then entN (u : Mt g k) a b else if a = b then 1 else 0 := by
      intro a b ha hb
      have := congrFun (congrFun ht ⟨a, ha⟩) ⟨b, hb⟩
      simpa [tl, Matrix.one_apply] using this
    rw [isUniUp_iff] at hu hB
    refine ⟨⟨(isUniUp_iff x).2 fun a b ha hb => ?_, fun a ha => ?_⟩, ?_⟩
    · by_cases h1 : a < k + 1
      · by_cases h2 : b < k + 1
        · rw [ht' a b h1 h2]
          split_ifs with h3 h4
          · exact hu a b h3.1 h3.2
          · exact ⟨fun h => by omega, fun _ => rfl⟩
          · exact ⟨fun _ => rfl, fun h => absurd h h4⟩
        · exact ⟨fun h => by omega, fun h => by omega⟩
      · by_cases h2 : b < k + 1
        · refine ⟨fun _ => ?_, fun h => by omega⟩
          exact (entN_fin x ⟨a, ha⟩ ⟨b, hb⟩).trans (hP ⟨a, ha⟩ ⟨b, hb⟩ h2 (by simpa using h1))
        · have := hB (a - (k + 1)) (b - (k + 1)) (by omega) (by omega)
          rw [entN_br _ _ _ (by omega) (by omega), show k + 1 + (a - (k + 1)) = a by omega,
            show k + 1 + (b - (k + 1)) = b by omega] at this
          exact ⟨fun h => this.1 (by omega), fun h => this.2 (by omega)⟩
    · rw [ht' a k (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
    · ext a b
      rw [tl, ht' a b (by omega) (by omega), if_pos ⟨a.2, b.2⟩, entN_fin]
  · rintro ⟨⟨hx, h0⟩, hu⟩
    have hx' := (isUniUp_iff x).1 hx
    have hu1 : IsUniUp (u : Mt g k) := by
      rw [hu, isUniUp_iff]
      intro a b ha hb
      rw [entN_tl _ _ ha hb]
      exact hx' a b (by omega) (by omega)
    refine ⟨hu1, ⟨fun a b h1 h2 => (hx a b).1 (by show (b : ℕ) < a; omega), ?_⟩, ?_⟩
    · rw [isUniUp_iff]
      intro a b ha hb
      rw [entN_br _ _ _ ha hb]
      have := hx' (k + 1 + a) (k + 1 + b) (by omega) (by omega)
      exact ⟨fun h => this.1 (by omega), fun h => this.2 (by omega)⟩
    · rw [val_diag1 _ u hu1]
      ext a b
      have ha := a.2
      have hb := b.2
      have := hx' a b (by omega) (by omega)
      simp only [tl]
      split_ifs with h
      · rw [hu, entN_tl _ _ h.1 h.2]
      · rcases lt_trichotomy (a : ℕ) b with hab | hab | hab
        · rw [Matrix.one_apply_ne (fun h' => by rw [h'] at hab; omega), show (b : ℕ) = k by omega]
          exact h0 a (by omega)
        · rw [this.2 hab, Fin.ext hab, Matrix.one_apply_eq]
        · rw [this.1 hab, Matrix.one_apply_ne (fun h' => by rw [h'] at hab; omega)]
end GlobalTheory.GLm.TraceTail
