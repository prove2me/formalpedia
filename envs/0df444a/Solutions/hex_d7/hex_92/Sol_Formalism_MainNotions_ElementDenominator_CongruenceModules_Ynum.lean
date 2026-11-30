-- Prove2me | solution 1 for Formalism.MainNotions.ElementDenominator.CongruenceModules.Ynum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:18:57.290301+00:00
-- url     : https://prove2.me/submissions/2f58e7fb-f5df-4f75-a894-40c324825e40

import Definitions.hex_ce.hex_e3.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheoremOfExplicit
import Definitions.hex_62.hex_b0.Def_Formalism_PadicSubsetSums_StableGradedCounts_LiftingTheExponent
import Definitions.hex_3a.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoremOfGoodExtensions
import Theorems.hex_77.hex_07.Thm_Formalism_MainNotions_ElementDenominator_CongruenceModules_leg
import Theorems.hex_fb.hex_e2.Thm_Formalism_MainNotions_ElementDenominator_CongruenceModules_logA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a2.hex_b2.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_natLog_le_logb
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator
set_option maxHeartbeats 800000
namespace Formalism.MainNotions.ElementDenominator.CongruenceModules
theorem _root_.solution : ∀ (l e s h h' S η : ℕ), l.Prime → l ≠ 2 → e * s = l - 1 → 1 ≤ h' → h' ≤ h + S + 1 → (((2 * (2 * ⌈(2 * e * h' : ℝ) / ((l : ℝ) - 1)⌉₊ - 1 + padicValNat l (2 * ⌈(2 * e * h' : ℝ) / ((l : ℝ) - 1)⌉₊ - 1).factorial) + 4 * (⌈(4 * h' : ℝ) / (s : ℝ)⌉₊ - 1 + padicValNat l (⌈(4 * h' : ℝ) / (s : ℝ)⌉₊ - 1).factorial) + e * (S + padicValNat l S.factorial + Nat.log l h') + max (2 * (⌈(4 * h' : ℝ) / (s : ℝ)⌉₊ - 1 + padicValNat l (⌈(4 * h' : ℝ) / (s : ℝ)⌉₊ - 1).factorial)) ⌈(η : ℝ) + 1 / 2 + Real.logb l h'⌉₊ : ℕ) : ℝ)) ≤ 80 * ((e : ℝ) * h / l + (e : ℝ) * S + (e : ℝ) * Real.logb l h + 1 + η) := by
  intro l e s h h' S η hp hl hes hh1 hh2
  have hl3 : 3 ≤ l := by have := hp.two_le; omega
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | h0
    · omega
    · exact h0
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · omega
    · exact h0
  have hel : e ≤ l := by nlinarith [Nat.sub_le l 1]
  have hL : (3 : ℝ) ≤ l := by exact_mod_cast hl3
  have hE : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hEl : (e : ℝ) ≤ l := by exact_mod_cast hel
  have hS : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hH : (1 : ℝ) ≤ h' := by exact_mod_cast hh1
  have hH2 : (h' : ℝ) ≤ h + S + 1 := by exact_mod_cast hh2
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hη0 : (0 : ℝ) ≤ η := Nat.cast_nonneg η
  have hES : (e : ℝ) * s = l - 1 := by
    have : ((e * s : ℕ) : ℝ) = ((l - 1 : ℕ) : ℝ) := by rw [hes]
    push_cast [Nat.cast_sub (show 1 ≤ l by omega)] at this
    exact this
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = h' / s := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxs : x * s = h' := by rw [hx]; field_simp
  have hxp : x * (l - 1) = e * h' := by rw [← hES, ← hxs]; ring
  have h1 : (2 * e * h' : ℝ) / (l - 1) = 2 * x := by
    rw [div_eq_iff (by linarith)]; linarith
  have h2 : (4 * h' : ℝ) / s = 4 * x := by rw [hx]; ring
  rw [h1, h2]
  have ha1 : 1 ≤ ⌈2 * x⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hb1 : 1 ≤ ⌈4 * x⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have ha2 : (⌈2 * x⌉₊ : ℝ) < 2 * x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb2 : (⌈4 * x⌉₊ : ℝ) < 4 * x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hρ := leg l (2 * ⌈2 * x⌉₊ - 1) hp hl
  have hσ := leg l (⌈4 * x⌉₊ - 1) hp hl
  have hκ := leg l S hp hl
  have ca : ((2 * ⌈2 * x⌉₊ - 1 : ℕ) : ℝ) = 2 * (⌈2 * x⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have cb : ((⌈4 * x⌉₊ - 1 : ℕ) : ℝ) = (⌈4 * x⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hb1]; push_cast; ring
  rw [ca] at hρ
  rw [cb] at hσ
  have hA := logA l h h' S hl3 hh1 hh2
  have hL1 : (1 : ℝ) < l := by linarith
  have hLh : 0 ≤ Real.logb l h := by
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · simp
    · exact Real.logb_nonneg hL1 (by exact_mod_cast h0)
  have hLh' : 0 ≤ Real.logb l h' := Real.logb_nonneg hL1 hH
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (h : ℝ) / l := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hul : u * l = h := by rw [hu]; field_simp
  have hN : ((Nat.log l h' : ℕ) : ℝ) ≤ Real.logb l h + 3 / 2 * S + 3 / 2 * u := by
    by_cases hlt : h' < l
    · rw [Nat.log_of_lt hlt]; push_cast; positivity
    · have h5 : (l : ℝ) ≤ h' := by exact_mod_cast (not_lt.1 hlt)
      have h6 := Real.natLog_le_logb h' l
      have h7 : 1 ≤ 3 / 2 * u + S / 2 := by
        by_contra hc
        push Not at hc
        nlinarith [mul_nonneg hS0 (sub_nonneg.2 hL)]
      linarith
  have hy : (⌈(η : ℝ) + 1 / 2 + Real.logb l h'⌉₊ : ℝ) < (η : ℝ) + 1 / 2 + Real.logb l h' + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hx1 : x ≤ 3 / 2 * (e * u + e * S / 3 + 1) := by
    have e1 : (e : ℝ) * h' ≤ (e * u + e * S / 3 + 1) * l := by
      have : (e : ℝ) * h' ≤ e * (h + S + 1) := mul_le_mul_of_nonneg_left hH2 (by linarith)
      have e2 : (e : ℝ) * S * 3 ≤ e * S * l := mul_le_mul_of_nonneg_left hL (by positivity)
      have e3 : (e : ℝ) * u * l = e * h := by rw [mul_assoc, hul]
      linarith
    have e4 : x * (2 / 3 * l) ≤ x * (l - 1) := mul_le_mul_of_nonneg_left (by linarith) hx0.le
    have hl0 : (0 : ℝ) < l := by linarith
    have e5 : x * l ≤ 3 / 2 * (e * u + e * S / 3 + 1) * l := by linarith
    exact le_of_mul_le_mul_right e5 hl0
  have eu : (e : ℝ) * h / l = e * u := by rw [hu]; ring
  rw [eu]
  generalize 2 * ⌈2 * x⌉₊ - 1 + padicValNat l (2 * ⌈2 * x⌉₊ - 1).factorial = ρ at hρ ⊢
  generalize ⌈4 * x⌉₊ - 1 + padicValNat l (⌈4 * x⌉₊ - 1).factorial = σ at hσ ⊢
  generalize S + padicValNat l S.factorial = κ at hκ ⊢
  generalize ⌈(η : ℝ) + 1 / 2 + Real.logb l h'⌉₊ = y at hy ⊢
  generalize Nat.log l h' = N at hN ⊢
  have hm : max (2 * σ) y ≤ 2 * σ + y := by omega
  have hm' : ((max (2 * σ) y : ℕ) : ℝ) ≤ 2 * σ + y := by exact_mod_cast hm
  have k1 : (e : ℝ) * κ ≤ e * (3 / 2 * S) := mul_le_mul_of_nonneg_left hκ (by linarith)
  have k2 : (e : ℝ) * N ≤ e * (Real.logb l h + 3 / 2 * S + 3 / 2 * u) :=
    mul_le_mul_of_nonneg_left hN (by linarith)
  have k3 : (S : ℝ) ≤ e * S := le_mul_of_one_le_left hS0 hE
  have k4 : Real.logb l h ≤ e * Real.logb l h := le_mul_of_one_le_left hLh hE
  have k5 : 0 ≤ (e : ℝ) * u := by positivity
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add]
  simp only [Nat.cast_ofNat]
  linarith
end Formalism.MainNotions.ElementDenominator.CongruenceModules
