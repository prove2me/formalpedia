-- Prove2me | solution 1 for Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.addVal_pow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:42:38.152984+00:00
-- url     : https://prove2.me/submissions/8c6b7951-4c12-4084-b57c-a36290042b2f

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_39.hex_4d.Def_Formalism_CharacterColumnKernels_Assemble
import Definitions.hex_e3.hex_b4.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CongMem
import Definitions.hex_4d.hex_3b.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_a6.hex_23.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IsUnitDetOfConst
import Definitions.hex_5f.hex_87.Def_Formalism_CharacterColumnKernels_StatLowestInZ
import Definitions.hex_10.hex_ba.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelLengthBound
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_c4.hex_21.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SumIteLe
import Definitions.hex_5e.hex_ea.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SplitFibre
import Definitions.hex_8f.hex_81.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SpacedProductLowerBound
import Definitions.hex_04.hex_30.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IdemNormalForm
import Mathlib
import Definitions.hex_15.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SmulEqZeroIffCrit
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Theorems.hex_ca.hex_31.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_addVal_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_34.hex_28.Thm_Formalism_NG_character_column_kernel_length_bound
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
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
attribute [local simp] Formalism.NG.epsMap_apply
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
open Module IsDiscreteValuationRing Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.TruncatedSeriesCountingIdentities
open Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
theorem _root_.solution (l : ℕ) [Fact l.Prime] [Algebra ℤ_[l] O] (hl0 : (l : O) ≠ 0)
    (hlu : ¬ IsUnit (l : O)) (s₀ : ℕ) (h1 : 1 ≤ s₀) (h2 : l = 2 → 2 ≤ s₀) (u : ℤ_[l]ˣ) (k : ℕ)
    (hk : 0 < k) :
    addVal O ((algebraMap ℤ_[l] O (1 + (l : ℤ_[l]) ^ s₀ * (u : ℤ_[l]))) ^ k - 1) =
      ((s₀ + padicValNat l k : ℕ) : ℕ∞) * addVal O (l : O) := by
  set y : ℤ_[l] := 1 + (l : ℤ_[l]) ^ s₀ * (u : ℤ_[l]) with hy
  set m : ℕ := s₀ + padicValNat l k with hm
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec (m + 1) y)
  set x : ℤ := ((y.appr (m + 1) : ℕ) : ℤ) with hx
  have hyx : y = (x : ℤ_[l]) + (l : ℤ_[l]) ^ (m + 1) * z := by
    have : (x : ℤ_[l]) = ((y.appr (m + 1) : ℕ) : ℤ_[l]) := by rw [hx]; push_cast; rfl
    rw [this, ← hz]
    ring
  have hms : m + 1 = s₀ + (padicValNat l k + 1) := by omega
  have hx1 : ((x - 1 : ℤ) : ℤ_[l]) =
      (l : ℤ_[l]) ^ s₀ * ((u : ℤ_[l]) - (l : ℤ_[l]) ^ (padicValNat l k + 1) * z) := by
    have h : (x : ℤ_[l]) = y - (l : ℤ_[l]) ^ (m + 1) * z := by rw [hyx]; ring
    push_cast
    rw [h, hy, hms, pow_add]
    ring
  have hd1 : (l : ℤ) ^ s₀ ∣ x - 1 := by
    rw [← PadicInt.pow_p_dvd_int_iff, hx1]
    exact Dvd.intro _ rfl
  have hd2 : ¬ (l : ℤ) ^ (s₀ + 1) ∣ x - 1 := by
    rw [← PadicInt.pow_p_dvd_int_iff, hx1, pow_succ]
    intro h
    have hp0 : (l : ℤ_[l]) ^ s₀ ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
    have h3 := (mul_dvd_mul_iff_left hp0).mp h
    have h4 : (l : ℤ_[l]) ∣ (u : ℤ_[l]) := by
      have h5 : (l : ℤ_[l]) ∣ (l : ℤ_[l]) ^ (padicValNat l k + 1) * z :=
        Dvd.dvd.mul_right (dvd_pow_self _ (Nat.succ_ne_zero _)) _
      have := dvd_add h3 h5
      simpa using this
    exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_unit h4 u.isUnit)
  have hcore := Formalism.NG.character_column_kernel_length_bound l s₀ h1 h2 x hd1 hd2 0 k hk
  rw [pow_zero, Nat.sub_zero] at hcore
  have hne : x ^ k - 1 ≠ 0 := by
    intro h0
    rw [h0, padicValInt.zero] at hcore
    omega
  have hA := addVal_int (O := O) l hlu (x ^ k - 1) hne
  rw [hcore] at hA
  obtain ⟨q, hq⟩ : (algebraMap ℤ_[l] O y - (x : O)) ∣ (algebraMap ℤ_[l] O y) ^ k - (x : O) ^ k :=
    sub_dvd_pow_sub_pow _ _ _
  have hyO : algebraMap ℤ_[l] O y - (x : O) = (l : O) ^ (m + 1) * algebraMap ℤ_[l] O z := by
    rw [hyx, map_add, map_mul, map_pow, map_natCast, map_intCast]
    ring
  have hsplit : (algebraMap ℤ_[l] O y) ^ k - 1 =
      ((x ^ k - 1 : ℤ) : O) + (l : O) ^ (m + 1) * (algebraMap ℤ_[l] O z * q) := by
    have : (algebraMap ℤ_[l] O y) ^ k = (x : O) ^ k + (l : O) ^ (m + 1) * algebraMap ℤ_[l] O z * q := by
      rw [← hyO, ← hq]
      ring
    rw [this]
    push_cast
    ring
  obtain ⟨e, he⟩ : ∃ e : ℕ, addVal O (l : O) = (e : ℕ∞) :=
    ⟨(addVal O (l : O)).toNat, (ENat.natCast_toNat (fun h => hl0 (addVal_eq_top_iff.mp h))).symm⟩
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at he
      exact absurd (addVal_eq_zero_iff.mp (by simpa using he)) hlu
    · exact h
  have hlt : addVal O ((x ^ k - 1 : ℤ) : O) <
      addVal O ((l : O) ^ (m + 1) * (algebraMap ℤ_[l] O z * q)) := by
    rw [hA, addVal_mul, addVal_pow, he]
    have h6 : ((m : ℕ) : ℕ∞) * (e : ℕ∞) < (m + 1) • (e : ℕ∞) := by
      rw [nsmul_eq_mul]
      have : m * e < (m + 1) * e := by nlinarith
      exact_mod_cast this
    exact lt_of_lt_of_le h6 le_self_add
  rw [hsplit, AddValuation.map_add_eq_of_lt_left _ hlt, hA]
end Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
