-- Prove2me | solution 1 for GlobalTheory.DegAsm.sum_pairBd_mul_datBd_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:30.284158+00:00
-- url     : https://prove2.me/submissions/3a8344ca-f1df-4a38-87dc-985af4cc0b60

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PairBdNonneg
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_c5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPairBdMulDatBdLe
import Theorems.hex_ee.hex_bc.Thm_GlobalTheory_DegAsm_parith_small
import Theorems.hex_3f.hex_04.Thm_GlobalTheory_DegAsm_parith_const
import Theorems.hex_a0.hex_bc.Thm_GlobalTheory_DegAsm_parith_sum
import Theorems.hex_84.hex_89.Thm_GlobalTheory_DegAsm_parith_abs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm
set_option maxHeartbeats 1600000
namespace GlobalTheory.DegAsm
theorem _root_.solution : ∀ Ca : ℝ, 1 ≤ Ca → ∃ Ch Cl : ℝ, 0 ≤ Ch ∧ ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (k r m g T : ℕ) (b Del Del' Db Db' S S' : ℝ), Module.finrank ℚ K = 2 * Formalism.HermitianLatticesTheory.fDeg K → m = 2 * r + 2 → Cl ≤ m → m ^ 4 ≤ Formalism.HermitianLatticesTheory.fDeg K → m ^ 5 * Formalism.HermitianLatticesTheory.fDeg K ≤ k → Cl * ((m : ℝ) ^ 2 * Real.log b) ≤ k → Real.log (Formalism.HermitianLatticesTheory.fDeg K) ≤ Real.sqrt r → 2 ≤ b → 1 ≤ Formalism.HermitianLatticesTheory.vInv K → 2 * Formalism.HermitianLatticesTheory.vInv K ≤ b → ((k : ℝ) * b) ^ 8 ≤ g → 1 ≤ T → (T : ℝ) ≤ b ^ (Ca * m) → 1 ≤ S → 1 ≤ S' → 1 ≤ Del → 1 ≤ Del' → 1 ≤ Db → 1 ≤ Db' → Del ≤ b ^ (Ca * (m : ℝ) ^ 2 * Formalism.HermitianLatticesTheory.fDeg K) * S ^ 2 → Del' ≤ b ^ (Ca * (m : ℝ) ^ 2 * Formalism.HermitianLatticesTheory.fDeg K) * S' ^ 2 → Db ≤ (b ^ (Ca * (m : ℝ) ^ 2 * Formalism.HermitianLatticesTheory.fDeg K) * S ^ 2) ^ r → Db' ≤ (b ^ (Ca * (m : ℝ) ^ 2 * Formalism.HermitianLatticesTheory.fDeg K) * S' ^ 2) ^ r → ∑ x ∈ Finset.Icc 1 ⌊Del⌋₊, ∑ x' ∈ Finset.Icc 1 ⌊Del'⌋₊, pairBd K k g r T x x' * (datBd K k r Del Db ((T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) x * datBd K k r Del' Db' ((T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) x') ≤ (Del ^ ((k : ℝ) / 2) * (b ^ (Ch * (m : ℝ) ^ 2 * Formalism.HermitianLatticesTheory.fDeg K)) ^ (Ch * (r : ℝ) ^ 4) * S ^ (16 * (k : ℝ))) * (Del' ^ ((k : ℝ) / 2) * (b ^ (Ch * (m : ℝ) ^ 2 * Formalism.HermitianLatticesTheory.fDeg K)) ^ (Ch * (r : ℝ) ^ 4) * S' ^ (16 * (k : ℝ))) := by
  intro Ca hCa
  refine ⟨300000 * Ca, 42 * Ca, by linarith, ?_⟩
  intro K _ _ _ k r m g T b Del Del' Db Db' S S' hfin hm hCm hmf hmk hCk hlog hb hv hvb hg hT hTb hS hS' hD hD' hDb hDb'
    hDA hDA' hDbA hDbA'
  have hm42 : 42 ≤ m := by
    have : (42 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hr : 1 ≤ r := by omega
  have hrm : r ≤ m := by omega
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm5 : 42 ^ 5 ≤ m ^ 5 := by gcongr
  have hm4 : 42 ^ 4 ≤ m ^ 4 := by gcongr
  have hr4 : r ^ 4 ≤ m ^ 4 := by gcongr
  have hc : cf K ≤ 4 * r := by
    have hf0 : (0 : ℝ) < Formalism.HermitianLatticesTheory.fDeg K := by exact_mod_cast (by omega : 0 < Formalism.HermitianLatticesTheory.fDeg K)
    unfold cf
    rw [hfin]
    push_cast
    rw [Real.logb_mul (by norm_num) hf0.ne', Real.logb_self_eq_one (by norm_num), Real.logb]
    have h2 := Real.log_two_gt_d9
    have hs : Real.sqrt r ≤ r := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have : Real.log (Formalism.HermitianLatticesTheory.fDeg K) / Real.log 2 ≤ 2 * r := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  obtain ⟨f, hfdef⟩ : ∃ f, f = Formalism.HermitianLatticesTheory.fDeg K := ⟨_, rfl⟩
  rw [← hfdef] at hmf hmk hlog hDA hDA' hDbA hDbA'
  have hf1 : 1 ≤ f := by omega
  have hf1' : (1 : ℝ) ≤ f := by exact_mod_cast hf1
  have hm1' : (1 : ℝ) ≤ m := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hk1 : 42 ^ 5 * f ≤ k := le_trans (by gcongr) hmk
  have hfb : (f : ℝ) ≤ b ^ (2 * r) := by
    have hs : Real.sqrt r ≤ r := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    calc (f : ℝ) = Real.exp (Real.log f) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (r * 1) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 ^ r := Real.exp_nat_mul _ _
      _ ≤ (b ^ 2) ^ r := by
        gcongr
        have := Real.exp_one_lt_d9
        nlinarith
      _ = _ := by rw [← pow_mul]
  have hpow : ∀ n : ℕ, n ≤ m ^ 2 * f → b ^ n ≤ b ^ (Ca * (m : ℝ) ^ 2 * f) := by
    intro n hn
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    have h1 : (n : ℝ) ≤ (m : ℝ) ^ 2 * f := by exact_mod_cast hn
    have h2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * f := by positivity
    nlinarith
  have hmf2 : m ^ 2 ≤ m ^ 2 * f := Nat.le_mul_of_pos_right _ hf1
  have hmm : 42 * m ≤ m ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right m hm42
  have hA : 1 ≤ b ^ (Ca * (m : ℝ) ^ 2 * f) := by simpa using hpow 0 (by omega)
  have hTA : (T : ℝ) ^ f ≤ b ^ (Ca * (m : ℝ) ^ 2 * f) := by
    calc (T : ℝ) ^ f ≤ (b ^ (Ca * m)) ^ f := by gcongr
      _ = b ^ (Ca * m * f) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hb1
        gcongr
        exact le_self_pow₀ hm1' (by norm_num)
  have h8 : (8 : ℝ) ^ (r + 1) ≤ b ^ (Ca * (m : ℝ) ^ 2 * f) := by
    refine le_trans ?_ (hpow (3 * (r + 1)) (by omega))
    rw [pow_mul]
    gcongr
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ b ^ 3 := by gcongr
  have hf2 : (f : ℝ) ^ 2 ≤ b ^ (Ca * (m : ℝ) ^ 2 * f) := by
    refine le_trans ?_ (hpow (2 * r * 2) (by omega))
    rw [pow_mul]
    gcongr
  have hsm := parith_small k f g b (Ca * (m : ℝ) ^ 2) hb (by omega) hf1 (by omega) (by linarith) hg
  have hco := le_trans (parith_const r f hr hf1 b (2 * Formalism.HermitianLatticesTheory.vInv K) (cf K) hb (by linarith) hvb hc hfb)
    (pow_le_pow_left₀ (by positivity) (hpow (r ^ 2 * f) (by gcongr)) 183)
  subst hfdef
  refine le_trans (parith_sum K k g r T hr _ S S' Del Del' Db Db' hA hS hS' hD hD' hDb hDb' hDA hDA' hDbA hDbA' hT hTA hc hv
    h8 hf2 hsm hco) ?_
  have hAB : b ^ (Ca * (m : ℝ) ^ 2 * Formalism.HermitianLatticesTheory.fDeg K) ≤ b ^ (300000 * Ca * (m : ℝ) ^ 2 * Formalism.HermitianLatticesTheory.fDeg K) := by
    apply Real.rpow_le_rpow_of_exponent_le hb1
    gcongr
    linarith
  have hkr : 300000 * r ^ 4 ≤ k := by omega
  have hD0 : 0 ≤ Del := by linarith
  have hD0' : 0 ≤ Del' := by linarith
  exact mul_le_mul
    (parith_abs k r _ _ S _ hA hAB hS (by linarith) hkr _ (by positivity))
    (parith_abs k r _ _ S' _ hA hAB hS' (by linarith) hkr _ (by positivity)) (by positivity) (by positivity)
end GlobalTheory.DegAsm
