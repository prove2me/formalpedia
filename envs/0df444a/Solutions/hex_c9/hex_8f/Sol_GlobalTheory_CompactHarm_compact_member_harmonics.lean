-- Prove2me | solution 1 for GlobalTheory.CompactHarm.compact_member_harmonics
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:48:48.263036+00:00
-- url     : https://prove2.me/submissions/24fc7a9d-74b1-4b7b-805c-70b6152a2c43

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Theorems.hex_3f.hex_ed.Thm_GlobalTheory_CompactHarm_mem_iff_jointTop
import Theorems.hex_40.hex_9c.Thm_GlobalTheory_CompactHarm_pad_values
import Theorems.hex_57.hex_d0.Thm_GlobalTheory_CompactHarm_zVar_inj
import Theorems.hex_49.hex_04.Thm_P2M_GlobalTheory_CompactHarm_yVar__inj_b75164e28a5b
import Theorems.hex_5b.hex_d0.Thm_GlobalTheory_CompactHarm_zVar_ne
import Theorems.hex_99.hex_f5.Thm_GlobalTheory_CompactHarm_zVar_or
import Theorems.hex_6c.hex_90.Thm_GlobalTheory_CompactHarm_sum_abs_mixedWeight
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_a7.hex_94.Thm_GlobalTheory_CompactHarm_exists_unique_jointTop
import Theorems.hex_a6.hex_5c.Thm_GlobalTheory_CompactHarm_mixedWeight_restrict
import Theorems.hex_99.hex_3e.Thm_GlobalTheory_CompactHarm_sum_castLE
import Theorems.hex_2c.hex_ca.Thm_GlobalTheory_CompactHarm_weights_of_jointTop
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
attribute [local simp] GlobalTheory.Capelli.polar_apply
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm
open GlobalTheory GlobalTheory.CompactHarm
variable {m k l : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution : ∀ (m k l : ℕ) (μ : Ix m 0 → ℚ) (μ' : Ix k l → ℚ), (JointShape m 0 k l μ μ' → Module.finrank ℂ ↥(hwSub (fockAct1 m 0 k l) μ ⊓ hwSub (fockAct2 m 0 k l) μ' ⊓ Submodule.span ℂ (harm1 m 0 k l)) = 1) ∧ (∀ P ∈ hwSub (fockAct1 m 0 k l) μ ⊓ hwSub (fockAct2 m 0 k l) μ' ⊓ Submodule.span ℂ (harm1 m 0 k l), P ≠ 0 → (∃ d : ℕ, (d : ℚ) = degW (cPair k l) μ ∧ P ∈ homog (Ix m 0 × Ix k l) d) ∧ ∃ a b : List ℤ, (∀ v ∈ a, 0 < v) ∧ (∀ v ∈ b, v < 0) ∧ a.length + b.length ≤ m ∧ a.length ≤ k ∧ b.length ≤ l ∧ shiftNu (cPair k l) μ = ofBlocks (pad a (m - a.length - b.length) b) [] ∧ shiftNu (cPair m 0) μ' = ofBlocks (pad a (k - a.length) []) (pad [] (l - b.length) b)) := by
  intro m k l μ μ'
  constructor
  · rintro ⟨la, lb, lc, ld, ha, -, hb, -, pa, pb, -, -, h1, h2, h3, h4, e1, e2⟩
    obtain rfl : lc = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : ld = [] := List.length_eq_zero_iff.1 (by omega)
    simp only [List.length_nil, add_zero, zero_add, Nat.sub_zero] at h3 h4 e1 e2
    have ha' : ∀ i, 0 ≤ la.getD i 0 := fun i => by
      by_cases hi : i < la.length
      · rw [List.getD_eq_getElem _ _ hi]; exact (ha _ (List.getElem_mem _)).le
      · rw [List.getD_eq_default _ _ (by omega)]
    have hb' : ∀ i, lb.getD i 0 ≤ 0 := fun i => by
      by_cases hi : i < lb.length
      · rw [List.getD_eq_getElem _ _ hi]; exact (hb _ (List.getElem_mem _)).le
      · rw [List.getD_eq_default _ _ (by omega)]
    have mono : ∀ L : List ℤ, L.Pairwise (· ≥ ·) → ∀ i j, i ≤ j → j < L.length →
        L.getD j 0 ≤ L.getD i 0 := fun L hL i j hij hj => by
      rcases hij.eq_or_lt with rfl | hij
      · rfl
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hij.trans hj)]
      exact List.pairwise_iff_getElem.1 hL i j _ _ hij
    obtain ⟨a, hae⟩ : ∃ a : Fin k → ℕ, ∀ c, (a c : ℤ) = la.getD c 0 :=
      ⟨fun c => (la.getD c 0).toNat, fun c => Int.toNat_of_nonneg (ha' c)⟩
    obtain ⟨b, hbe⟩ : ∃ b : Fin l → ℕ, ∀ d, (b d : ℤ) =
        if (d : ℕ) < lb.length then -lb.getD (lb.length - 1 - d) 0 else 0 :=
      ⟨fun d => (if (d : ℕ) < lb.length then -lb.getD (lb.length - 1 - d) 0 else 0).toNat,
        fun d => Int.toNat_of_nonneg (by
          split_ifs
          · exact neg_nonneg.2 (hb' _)
          · rfl)⟩
    obtain ⟨v1, v2, v3⟩ := pad_values la lb a b h1 h3 h4 hae hbe
    obtain ⟨P₀, hP0, hP, hu⟩ := exists_unique_jointTop _ zVar_inj _ yVar'_inj zVar_ne zVar_or
      h1 h3 h4 a b
      (fun i j hij => by
        refine Int.ofNat_le.1 ?_
        rw [hae, hae]
        by_cases hj : (j : ℕ) < la.length
        · exact mono la pa i j hij hj
        · rw [List.getD_eq_default _ _ (by omega)]; exact ha' _)
      (fun i j hij => by
        refine Int.ofNat_le.1 ?_
        have hij' : (i : ℕ) ≤ j := hij
        rw [hbe, hbe]
        split_ifs with g1 g2 g2
        · exact neg_le_neg (mono lb pb _ _ (by omega) (by omega))
        · omega
        · exact neg_nonneg.2 (hb' _)
        · rfl)
      (fun c hc => by
        have := hae c
        rw [List.getD_eq_default _ _ hc] at this
        exact_mod_cast this)
      (fun c hc => by
        have := hbe c
        rw [if_neg (by omega)] at this
        exact_mod_cast this)
    have key : ∀ P, P ∈ hwSub (fockAct1 m 0 k l) μ ⊓ hwSub (fockAct2 m 0 k l) μ' ⊓
        Submodule.span ℂ (harm1 m 0 k l) ↔ JointTop (zVar m k l) (yVar' m k l)
          (fun i => (mixedWeight m a b i : ℂ)) (fun c => a c) (fun d => b d) P := fun P => by
      rw [mem_iff_jointTop, e1, e2]
      simp only [ofBlocks, v1, v2, v3, neg_neg, Rat.cast_intCast, Rat.cast_natCast]
    have : hwSub (fockAct1 m 0 k l) μ ⊓ hwSub (fockAct2 m 0 k l) μ' ⊓
        Submodule.span ℂ (harm1 m 0 k l) = ℂ ∙ P₀ := by
      refine le_antisymm (fun P h => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ((key _).2 hP))
      obtain ⟨r, rfl⟩ := hu P ((key P).1 h)
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    rw [this, finrank_span_singleton hP0]
  · intro P hP hP0
    obtain ⟨a, b, p, q, h, hp, hq, ha, hb, e1, e2, e3, hhom⟩ := weights_of_jointTop _ zVar_inj _
      yVar'_inj zVar_ne zVar_or _ _ _ hP0 ((mem_iff_jointTop μ μ' P).1 hP)
    have ha0 : ∀ c : Fin k, p ≤ c → a c = 0 := fun c hc => by have := ha c; omega
    have hb0 : ∀ c : Fin l, q ≤ c → b c = 0 := fun c hc => by have := hb c; omega
    have f1 : ∀ i, shiftNu (cPair k l) μ (.inl i) = mixedWeight m a b i := fun i => by
      exact_mod_cast congrFun e1 i
    have f2 : ∀ c, shiftNu (cPair m 0) μ' (.inl c) = a c := fun i => by
      exact_mod_cast congrFun e2 i
    have f3 : ∀ d : Fin l, -shiftNu (cPair m 0) μ' (.inr d.rev) = b d := fun i => by
      exact_mod_cast congrFun e3 i
    refine ⟨⟨_, ?_, hhom⟩, ?_⟩
    · have := sum_abs_mixedWeight h (fun c => a (Fin.castLE hp c)) (fun d => b (Fin.castLE hq d))
      rw [mixedWeight_restrict hp hq a b ha0 hb0,
        sum_castLE hp (fun c => (a c : ℤ)) fun c hc => by simp [ha0 c hc],
        sum_castLE hq (fun c => (b c : ℤ)) fun c hc => by simp [hb0 c hc]] at this
      simp only [degW, Fintype.sum_sum_type, f1, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact_mod_cast this.symm
    let la : List ℤ := List.ofFn fun c : Fin p => (a (Fin.castLE hp c) : ℤ)
    let lb : List ℤ := List.ofFn fun j : Fin q => -(b (Fin.castLE hq j.rev) : ℤ)
    have lla : la.length = p := List.length_ofFn
    have llb : lb.length = q := List.length_ofFn
    obtain ⟨v1, v2, v3⟩ := pad_values (m := m) la lb a b (by omega) (by omega) (by omega)
      (fun c => by
        by_cases hc : (c : ℕ) < p
        · rw [List.getD_eq_getElem _ _ (by omega)]; simp [la]
        · rw [List.getD_eq_default _ _ (by omega), ha0 c (by omega)]; rfl)
      (fun d => by
        split_ifs with hd
        · rw [List.getD_eq_getElem _ _ (by omega)]
          simp only [lb, List.getElem_ofFn, neg_neg]
          congr 2
          ext
          simp at hd ⊢
          omega
        · rw [hb0 d (by omega)]; rfl)
    refine ⟨la, lb, fun v hv => ?_, fun v hv => ?_, by omega, by omega, by omega, ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hv
      exact_mod_cast (ha _).2 c.2
    · obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hv
      exact neg_neg_of_pos (by exact_mod_cast (hb _).2 c.rev.2)
    · funext i
      rcases i with i | i
      · rw [f1, ← v1]; rfl
      · exact i.elim0
    · funext c
      rcases c with c | d
      · rw [f2, ← v2]; rfl
      · have g1 := f3 d.rev
        have g2 := v3 d.rev
        rw [Fin.rev_rev] at g1 g2
        rw [← g1, neg_neg] at g2
        exact g2.symm
end GlobalTheory.CompactHarm
