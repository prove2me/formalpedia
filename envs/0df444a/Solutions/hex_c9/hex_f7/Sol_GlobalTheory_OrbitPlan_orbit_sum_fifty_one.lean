-- Prove2me | solution 1 for GlobalTheory.OrbitPlan.orbit_sum_fifty_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:04:07.027987+00:00
-- url     : https://prove2.me/submissions/eba68e9b-11be-4e50-8498-f685b0208515

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_00.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DropLevelsBasic
import Definitions.hex_02.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MulFlowValLe
import Definitions.hex_ab.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ParametersSmallBoundStatement
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_c4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OrbitSumFiftyOne
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_OrbitPlan_exists_good
import Theorems.hex_e5.hex_ed.Thm_GlobalTheory_OrbitPlan_logTerm_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_25.Thm_GlobalTheory_BasicFlow_main
import Theorems.hex_1c.hex_9c.Thm_GlobalTheory_FlowProgramme_main
import Theorems.hex_c2.hex_e4.Thm_GlobalTheory_FlowScaling_main
import Theorems.hex_fe.hex_bf.Thm_GlobalTheory_LevelsOrbits_main
import Theorems.hex_3f.hex_7d.Thm_GlobalTheory_T_levelsUsed_balancedValue_orbitSums
import Theorems.hex_61.hex_15.Thm_GlobalTheory_T_sizeData_small_bound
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
open scoped BigOperators
open Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.OrbitPlan
namespace GlobalTheory.OrbitPlan
theorem _root_.solution : WindowedChoiceExistsWithBound := by
  intro l d _ hp hl hd he n m k S hn hk hS W Good hG
  classical
  have hW0 : (0 : ZMod d → ℝ) ≤ fun a => (W a : ℝ) := fun a => Nat.cast_nonneg _
  obtain ⟨ys, hflow, hsupp, hcard, hval⟩ :=
    GlobalTheory.BasicFlow.main.1 l d (by omega) (fun a => (W a : ℝ)) hW0 (i0 k l)
  obtain ⟨hodd, h3, -, hthl⟩ := GlobalTheory.T.levelsUsed_balancedValue_orbitSums.1 k l hk (by omega)
  have hex : ∀ a i, ∃ y : ℕ, (y ≠ 0 → y ∈ Good a i) ∧ (y : ℝ) ≤ ys a i ∧
      ys a i - y ≤ (S : ℝ) + 1 := by
    intro a i
    by_cases hc : i ∈ oddLevels d ∧ i < i0 k l
    · obtain ⟨y, hy, h1, h2⟩ := exists_good (hG a i hc.1 hc.2) (hflow.1 a i)
      exact ⟨y, fun _ => hy, h1, by linarith⟩
    · have : ys a i = 0 := hsupp a i (by
        by_cases h : i ∈ oddLevels d
        · left; by_contra h'; exact hc ⟨h, by omega⟩
        · right; exact h)
      refine ⟨0, fun h => absurd rfl h, by simp [this], ?_⟩
      simp only [this, Nat.cast_zero, sub_zero]; positivity
  choose y hyG hyle hyge using hex
  have hy0 : ∀ a i, ys a i = 0 → y a i = 0 := by
    intro a i h
    have := hyle a i
    rw [h] at this
    exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := by
    have : (5 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hle : ∀ a, (∑ i ∈ oddLevels d, l ^ i * y a i) +
      (∑ i ∈ oddLevels d, y (a - (i : ZMod d)) i) ≤ W a := by
    intro a
    have h1 : (∑ i ∈ oddLevels d, (l : ℝ) ^ i * y a i) ≤ ∑ i ∈ oddLevels d, (l : ℝ) ^ i * ys a i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hyle a i) (by positivity)
    have h2 : (∑ i ∈ oddLevels d, (y (a - (i : ZMod d)) i : ℝ)) ≤
        ∑ i ∈ oddLevels d, ys (a - (i : ZMod d)) i :=
      Finset.sum_le_sum fun i _ => hyle _ i
    have h3 := hflow.2 a
    have : (∑ i ∈ oddLevels d, (l : ℝ) ^ i * y a i) +
        (∑ i ∈ oddLevels d, (y (a - (i : ZMod d)) i : ℝ)) ≤ (W a : ℝ) := by
      simp only at h3
      linarith
    exact_mod_cast this
  let p : Plan l d W :=
    { y := y
      u := fun a => W a - ((∑ i ∈ oddLevels d, l ^ i * y a i) +
        (∑ i ∈ oddLevels d, y (a - (i : ZMod d)) i))
      supp := fun a i hi => hy0 a i (hsupp a i (Or.inr hi))
      bal := fun a => by have := hle a; omega }
  have hcard' : (((Finset.univ : Finset (ZMod d)) ×ˢ oddLevels d).filter
      fun x => y x.1 x.2 ≠ 0).card ≤ d := by
    refine le_trans (Finset.card_le_card ?_) hcard
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, fun h => hx.2 (hy0 _ _ h)⟩
  refine ⟨p, ⟨fun a i hi => hy0 a i (hsupp a i (Or.inl hi)), hyG, hcard'⟩, ?_⟩
  have hbal : ∀ a, (W a : ℝ) = (∑ i ∈ oddLevels d, (l : ℝ) ^ i * y a i) +
      (∑ i ∈ oddLevels d, (y (a - (i : ZMod d)) i : ℝ)) + (p.u a : ℝ) := by
    intro a
    have := p.bal a
    exact_mod_cast this
  set L : ℝ := (n : ℝ) * (Real.logb l n + 1) with hL
  have hL0 : 0 ≤ L := logTerm_nonneg hl hn
  have key := GlobalTheory.T.sizeData_small_bound l d (by omega) hd n m (thl k l) ((S : ℝ) + 1) (fun a => (W a : ℝ)) ys y
    (fun a => (p.u a : ℝ)) (fun _ => 0) (fun a => chBd l n m (p.u a)) (fun _ => 0)
    (fun a i => blockBd l n m i (y a i))
    (fun a i => (if y a i ≠ 0 then L else 0) +
      ((i : ℝ) + 1) * m * ((l : ℝ) ^ i + 1) * y a i / ((l : ℝ) - 1))
    hW0 hflow (by rw [hthl, inv_mul_eq_div]; exact hval) hyle hyge hy0
    (fun a => Nat.cast_nonneg _) (fun _ => le_rfl) (fun a => by rw [add_zero]; exact hbal a)
    (fun a i _ => by
      by_cases h : y a i = 0
      · simp [blockBd, h]
      · simp only [blockBd, bdP, h, if_false, ne_eq, not_false_eq_true, if_true, hL]
        linarith)
    (fun a => le_rfl) (fun _ => by simp)
  simp only [Finset.sum_const_zero, add_zero, zero_div, Finset.sum_add_distrib] at key

  have e1 : (∑ a, ∑ i ∈ oddLevels d, (if y a i ≠ 0 then L else 0)) ≤ d * L := by
    rw [← Finset.sum_product' (f := fun a i => if y a i ≠ 0 then L else 0), ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard') hL0
  have e2 : (n : ℝ) * ((S : ℝ) + 1) * (((Finset.univ : Finset (ZMod d)) ×ˢ oddLevels d).filter
      (fun p => ys p.1 p.2 ≠ 0)).card ≤ n * ((S : ℝ) + 1) * d :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
  have hi3 : (3 : ℝ) ≤ i0 k l := by exact_mod_cast h3
  have hrow : ∀ a, (∑ i ∈ oddLevels d,
      ((i : ℝ) + 1) * m * ((l : ℝ) ^ i + 1) * y a i / ((l : ℝ) - 1)) ≤
      (2 * ((i0 k l : ℝ) - 1) * m / ((l : ℝ) - 1)) * W a := by
    intro a
    have c0 : 0 ≤ 2 * ((i0 k l : ℝ) - 1) * m / ((l : ℝ) - 1) :=
      div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hl1.le
    have h1 : (∑ i ∈ oddLevels d, (l : ℝ) ^ i * y a i) ≤ W a := by
      have : (∑ i ∈ oddLevels d, l ^ i * y a i) ≤ W a := le_trans (Nat.le_add_right _ _) (hle a)
      exact_mod_cast this
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 c0)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases h : y a i = 0
    · simp [h]
    have hi1 : i < i0 k l := by
      by_contra h'
      exact h (hy0 a i (hsupp a i (Or.inl (by omega))))
    have hio : Odd i := (Finset.mem_filter.1 hi).2
    have hi2 : i + 2 ≤ i0 k l := by
      obtain ⟨s, hs⟩ := hio
      obtain ⟨t, ht⟩ := hodd
      omega
    have hi2' : (i : ℝ) + 1 ≤ (i0 k l : ℝ) - 1 := by
      have : (i : ℝ) + 2 ≤ i0 k l := by exact_mod_cast hi2
      linarith
    have hpow : (1 : ℝ) ≤ (l : ℝ) ^ i := one_le_pow₀ (by linarith)
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hl1.le
    have q : ((i : ℝ) + 1) * ((l : ℝ) ^ i + 1) ≤ ((i0 k l : ℝ) - 1) * (2 * (l : ℝ) ^ i) :=
      mul_le_mul hi2' (by linarith) (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_right q (show (0 : ℝ) ≤ (m : ℝ) * y a i by positivity)
    linarith
  have e3 := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (ZMod d))) => hrow a
  rw [← Finset.mul_sum] at e3
  have e4 : (m : ℝ) * (∑ a, (p.u a : ℝ)) / ((l : ℝ) - 1) ≤ m * (∑ a, (W a : ℝ)) / ((l : ℝ) - 1) := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)) hl1.le
    exact_mod_cast Nat.sub_le _ _
  have e5 : (2 * (i0 k l : ℝ) - 1) * m * (∑ a, (W a : ℝ)) / ((l : ℝ) - 1) =
      (2 * ((i0 k l : ℝ) - 1) * m / ((l : ℝ) - 1)) * (∑ a, (W a : ℝ)) +
        m * (∑ a, (W a : ℝ)) / ((l : ℝ) - 1) := by ring
  rw [e5]
  change (∑ a, ∑ i ∈ oddLevels d, blockBd l n m i (y a i)) + ∑ a, chBd l n m (p.u a) ≤ _
  linarith
end GlobalTheory.OrbitPlan
