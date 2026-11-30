-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.ord_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:58:24.811711+00:00
-- url     : https://prove2.me/submissions/174b20c5-644a-4fae-94c7-cec482dbfdbe

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Theorems.hex_d7.hex_a1.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_hOf_ord
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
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


section
noncomputable section
namespace Formalism.MainNotions.UnusedSlot33
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace PrimeReciprocalSums
private theorem two_pow_dvd_sq_pm_one_iff_of_odd (x : ℤ) (hx : Odd x) (N : ℕ) :
    ((2 : ℤ) ^ N ∣ x ^ 2 - 1 ∨ (2 : ℤ) ^ N ∣ x ^ 2 + 1) ↔
      ((2 : ℤ) ^ (N - 1) ∣ x - 1 ∨ (2 : ℤ) ^ (N - 1) ∣ x + 1) := by
  obtain ⟨k, rfl⟩ := hx
  rcases N with _ | _ | n
  · simp
  · simp only [pow_one, Nat.sub_self, pow_zero, one_dvd, or_true, iff_true]
    left
    exact ⟨2 * k ^ 2 + 2 * k, by ring⟩
  · rw [show n + 1 + 1 - 1 = n + 1 by omega]
    constructor
    · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
      · have h4 : (4 : ℤ) * (k * (k + 1)) = 4 * (2 ^ n * c) := by
          linear_combination hc
        have hkk : k * (k + 1) = 2 ^ n * c := mul_left_cancel₀ (by norm_num) h4
        rcases Int.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hcop : IsCoprime ((2 : ℤ) ^ n) (k + 1) := by
            apply IsCoprime.pow_left
            exact ⟨-r, 1, by rw [hr]; ring⟩
          obtain ⟨d, hd⟩ := hcop.dvd_of_dvd_mul_right ⟨c, hkk⟩
          left
          exact ⟨d, by linear_combination 2 * hd⟩
        · have hcop : IsCoprime ((2 : ℤ) ^ n) k := by
            apply IsCoprime.pow_left
            exact ⟨-r, 1, by rw [hr]; ring⟩
          obtain ⟨d, hd⟩ := hcop.dvd_of_dvd_mul_left ⟨c, hkk⟩
          right
          exact ⟨d, by linear_combination 2 * hd⟩
      · have h : (2 : ℤ) * (2 * (2 ^ n * c - k ^ 2 - k)) = 2 * 1 := by
          linear_combination (-1 : ℤ) * hc
        omega
    · rintro (⟨d, hd⟩ | ⟨d, hd⟩)
      · left
        exact ⟨d + 2 ^ n * d ^ 2, by linear_combination (2 * k + 2 ^ (n + 1) * d + 2) * hd⟩
      · left
        exact ⟨-d + 2 ^ n * d ^ 2, by linear_combination (2 * k + 2 + 2 ^ (n + 1) * d - 2) * hd⟩
private theorem two_pow_dvd_pow_two_pow_pm_one_iff_of_odd (x : ℤ) (hx : Odd x) (j : ℕ) : ∀ N : ℕ,
    ((2 : ℤ) ^ N ∣ x ^ (2 ^ j) - 1 ∨ (2 : ℤ) ^ N ∣ x ^ (2 ^ j) + 1) ↔
      ((2 : ℤ) ^ (N - j) ∣ x - 1 ∨ (2 : ℤ) ^ (N - j) ∣ x + 1) := by
  induction j with
  | zero => intro N; simp
  | succ j ih =>
    intro N
    rw [pow_succ, pow_mul, two_pow_dvd_sq_pm_one_iff_of_odd _ hx.pow N, ih (N - 1), show N - 1 - j = N - (j + 1) by omega]
private theorem intCast_eq_pm_one_zmod_two_pow_iff (M : ℕ) (a : ℤ) :
    ((a : ZMod (2 ^ M)) = 1 ∨ (a : ZMod (2 ^ M)) = -1) ↔
      ((2 : ℤ) ^ M ∣ a - 1 ∨ (2 : ℤ) ^ M ∣ a + 1) := by
  have e : ((2 ^ M : ℕ) : ℤ) = (2 : ℤ) ^ M := by norm_num
  have h1 : (a : ZMod (2 ^ M)) = 1 ↔ (2 : ℤ) ^ M ∣ a - 1 := by
    rw [show (1 : ZMod (2 ^ M)) = ((1 : ℤ) : ZMod (2 ^ M)) from Int.cast_one.symm,
      ZMod.intCast_eq_intCast_iff_dvd_sub, e, dvd_sub_comm]
  have h2 : (a : ZMod (2 ^ M)) = -1 ↔ (2 : ℤ) ^ M ∣ a + 1 := by
    rw [show (-1 : ZMod (2 ^ M)) = ((-1 : ℤ) : ZMod (2 ^ M)) by simp,
      ZMod.intCast_eq_intCast_iff_dvd_sub, e, show (-1 : ℤ) - a = -(a + 1) by ring, dvd_neg]
  rw [h1, h2]
private theorem mem_zpowers_neg_one_iff_eq_one_or_neg_one (N : ℕ) (x : (ZMod N)ˣ) :
    x ∈ Subgroup.zpowers (-1 : (ZMod N)ˣ) ↔ x = 1 ∨ x = -1 := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with hk | hk
    · left
      exact hk.neg_one_zpow
    · right
      exact hk.neg_one_zpow
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩
private theorem exists_addOrderOf_eq_two_pow_of_zmod_two_pow (e : ℕ) (x : ZMod (2 ^ e)) : ∃ k ≤ e, addOrderOf x = 2 ^ k := by
  have h : addOrderOf x ∣ 2 ^ e := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact (Nat.dvd_prime_pow Nat.prime_two).mp h
end PrimeReciprocalSums
open PrimeReciprocalSums
end Formalism.MainNotions.UnusedSlot33
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
namespace Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
theorem _root_.solution (e l j : ℕ) (hl : Nat.Coprime l 2) :
    ordH (hOf e l) ≤ 2 ^ j ↔
      ((l : ZMod (2 ^ (e + 2 - j))) = 1 ∨ (l : ZMod (2 ^ (e + 2 - j))) = -1) := by
  have hmod : l % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one l with h | h
    · exfalso
      have h2 : 2 ∣ Nat.gcd l 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (dvd_refl 2)
      rw [Nat.Coprime.gcd_eq_one hl] at h2
      omega
    · exact h
  have hodd : Odd (l : ℤ) := by
    refine ⟨((l / 2 : ℕ) : ℤ), ?_⟩
    have h := Nat.div_add_mod l 2
    rw [hmod] at h
    exact_mod_cast h.symm
  obtain ⟨k, -, hk⟩ := exists_addOrderOf_eq_two_pow_of_zmod_two_pow e (hOf e l)
  have hord := hOf_ord e l hl
  unfold ordH at hord
  rw [hk] at hord
  unfold ordH
  rw [hk, Nat.pow_le_pow_iff_right (by norm_num : 1 < 2), ← Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2), hord,
    orderOf_dvd_iff_pow_eq_one]
  unfold hcl
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_zpowers_neg_one_iff_eq_one_or_neg_one]
  simp only [Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, Units.val_neg]
  have h1 := intCast_eq_pm_one_zmod_two_pow_iff (e + 2) ((l : ℤ) ^ (2 ^ j))
  have h2 := intCast_eq_pm_one_zmod_two_pow_iff (e + 2 - j) (l : ℤ)
  push_cast at h1 h2
  rw [h1, h2]
  exact two_pow_dvd_pow_two_pow_pm_one_iff_of_odd (l : ℤ) hodd j (e + 2)
end Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
