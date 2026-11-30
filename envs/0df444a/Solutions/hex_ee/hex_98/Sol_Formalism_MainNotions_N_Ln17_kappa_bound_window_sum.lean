-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.kappa_bound_window_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:22:34.505133+00:00
-- url     : https://prove2.me/submissions/0667cd29-a335-4791-884a-397aa4750d22

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
import Definitions.hex_83.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SumPadicValIntWindowLe
import Theorems.hex_d8.hex_26.Thm_Formalism_MainNotions_N_Ln17_logb_natCast_nonneg
import Theorems.hex_5d.hex_7a.Thm_Formalism_MainNotions_N_Ln17_sum_padicValInt_Ico_le_div_sub_one_add_logb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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


section
noncomputable section
open Classical Finset
namespace Formalism.MainNotions.N.Ln17
private theorem sum_biUnion_le_sum_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (t : ι → Finset ℤ) (f : ℤ → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    have h2 := Finset.sum_union_inter (s₁ := t j) (s₂ := s.biUnion t) (f := f)
    omega
end Formalism.MainNotions.N.Ln17
end
end

set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (ell S h : ℕ) (a : Fin ell → ℤ)
    (ha : ∀ k, ∀ i ∈ Finset.Ico (a k) (a k + S), i ≠ 0 ∧ |i| ≤ (h : ℤ))
    (JS : Finset ℤ) (hJS : JS ⊆ Finset.univ.biUnion fun k => Finset.Ico (a k) (a k + S)) :
    (ell ≤ 3 → (((ell + ∑ i ∈ JS.erase 0, (ell + 1 + padicValInt l i) : ℕ) : ℝ)) ≤
      13 * S + 3 * Real.logb l (2 * (h : ℝ)) + 3) ∧
    (∀ R : ℕ, 1 ≤ R → ell ≤ R → (((ell + ∑ i ∈ JS.erase 0, (ell + 1 + padicValInt l i) : ℕ) : ℝ)) ≤
      3 * (R : ℝ) ^ 2 * (S + 1 + Real.logb l (2 * (h : ℝ)))) := by
  have hl1 : (1:ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hl11 : (11:ℝ) ≤ l := by exact_mod_cast hl
  have hlm : (10:ℝ) ≤ (l:ℝ) - 1 := by linarith
  have hL0 : 0 ≤ Real.logb l (h:ℝ) := logb_natCast_nonneg l hl1 h
  have hL2 : Real.logb l (h:ℝ) ≤ Real.logb l (2 * (h:ℝ)) := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · simp [h0]
    · have : (0:ℝ) < h := by exact_mod_cast h0
      exact Real.logb_le_logb_of_le hl1 this (by linarith)
  have hsub : JS.erase 0 ⊆ Finset.univ.biUnion fun k => Finset.Ico (a k) (a k + S) :=
    (Finset.erase_subset _ _).trans hJS
  have hC : (JS.erase 0).card ≤ ell * S := by
    calc (JS.erase 0).card ≤ (Finset.univ.biUnion fun k => Finset.Ico (a k) (a k + S)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k, (Finset.Ico (a k) (a k + S)).card := Finset.card_biUnion_le
      _ = ell * S := by simp
  have h1 : ∑ i ∈ JS.erase 0, padicValInt l i ≤ ∑ k, ∑ i ∈ Finset.Ico (a k) (a k + S), padicValInt l i :=
    (Finset.sum_le_sum_of_subset hsub).trans (sum_biUnion_le_sum_sum' _ _ _)
  have hV : ((∑ i ∈ JS.erase 0, padicValInt l i : ℕ) : ℝ) ≤ ell * (S / ((l:ℝ) - 1) + Real.logb l (h:ℝ)) := by
    calc ((∑ i ∈ JS.erase 0, padicValInt l i : ℕ) : ℝ)
        ≤ ((∑ k, ∑ i ∈ Finset.Ico (a k) (a k + S), padicValInt l i : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ∑ k, ((∑ i ∈ Finset.Ico (a k) (a k + S), padicValInt l i : ℕ) : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _k : Fin ell, (S / ((l:ℝ) - 1) + Real.logb l (h:ℝ)) :=
          Finset.sum_le_sum fun k _ => sum_padicValInt_Ico_le_div_sub_one_add_logb l (by omega) (a k) S h (ha k)
      _ = ell * (S / ((l:ℝ) - 1) + Real.logb l (h:ℝ)) := by simp [mul_add]
  have hQ : (((ell + ∑ i ∈ JS.erase 0, (ell + 1 + padicValInt l i)) : ℕ) : ℝ) =
      ell + (ell + 1) * ((JS.erase 0).card : ℝ) + ((∑ i ∈ JS.erase 0, padicValInt l i : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    push_cast
    ring
  have hCr : ((JS.erase 0).card : ℝ) ≤ ell * S := by exact_mod_cast hC
  have hS0 : (0:ℝ) ≤ S := by positivity
  have hX0 : 0 ≤ S / ((l:ℝ) - 1) := by positivity
  have hX : S / ((l:ℝ) - 1) ≤ S / 10 := div_le_div_of_nonneg_left hS0 (by norm_num) hlm
  have he0 : (0:ℝ) ≤ ell := by positivity
  have hC0 : (0:ℝ) ≤ ((JS.erase 0).card : ℝ) := by positivity
  have g1 : ((ell:ℝ) + 1) * ((JS.erase 0).card : ℝ) ≤ ((ell:ℝ) + 1) * (ell * S) :=
    mul_le_mul_of_nonneg_left hCr (by positivity)
  rw [hQ]
  refine ⟨fun h3 => ?_, fun R hR hR' => ?_⟩
  · have he3 : (ell:ℝ) ≤ 3 := by exact_mod_cast h3
    have g2 : ((ell:ℝ) + 1) * (ell * S) ≤ 12 * S := by
      have : ((ell:ℝ) + 1) * ell ≤ 12 := by nlinarith
      nlinarith
    have g3 : (ell:ℝ) * (S / ((l:ℝ) - 1) + Real.logb l (h:ℝ)) ≤ 3 * (S / ((l:ℝ) - 1) + Real.logb l (h:ℝ)) :=
      mul_le_mul_of_nonneg_right he3 (by positivity)
    linarith
  · have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hR
    have her : (ell:ℝ) ≤ R := by exact_mod_cast hR'
    have g2 : ((ell:ℝ) + 1) * (ell * S) ≤ 2 * (R:ℝ) ^ 2 * S := by
      have : ((ell:ℝ) + 1) * ell ≤ 2 * (R:ℝ) ^ 2 := by nlinarith
      nlinarith
    have her2 : (ell:ℝ) ≤ (R:ℝ) ^ 2 := by nlinarith
    have g3 : (ell:ℝ) * (S / ((l:ℝ) - 1) + Real.logb l (h:ℝ)) ≤ (R:ℝ) ^ 2 * (S + Real.logb l (2 * (h:ℝ))) :=
      mul_le_mul her2 (by linarith) (by positivity) (by positivity)
    have g4 : 0 ≤ (R:ℝ) ^ 2 * Real.logb l (2 * (h:ℝ)) := mul_nonneg (by positivity) (by linarith)
    nlinarith
end Formalism.MainNotions.N.Ln17
