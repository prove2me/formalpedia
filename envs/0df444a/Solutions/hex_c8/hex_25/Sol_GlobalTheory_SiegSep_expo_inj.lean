-- Prove2me | solution 1 for GlobalTheory.SiegSep.expo_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:37:09.278907+00:00
-- url     : https://prove2.me/submissions/abde5179-62fc-4f4a-8bf8-10e53682bb87

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleOfSl2Action
import Definitions.hex_f4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruence
import Theorems.hex_99.hex_89.Thm_GlobalTheory_SiegSep_expo_two
import Theorems.hex_f8.hex_25.Thm_GlobalTheory_Sieg_Per_expo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.SiegSep
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ
namespace GlobalTheory.SiegSep
theorem _root_.solution (c M a a' : ℕ) (hc : 1 < c) (hcM : c ≡ 1 [MOD M]) (ha : a < M) (ha' : a' < M)
    (h : expo c M a = expo c M a') : a = a' ∨ a + a' = M := by
  have hM : 0 < M := by omega
  obtain ⟨t, ht⟩ : M ∣ c - 1 := (Nat.modEq_iff_dvd' (by omega)).1 hcM.symm
  have hc' : c = 1 + t * M := by
    have := Nat.eq_add_of_sub_eq (by omega) ht
    rw [this]; ring
  subst hc'
  have e1 := expo_two t M a hM ha
  have e2 := expo_two t M a' hM ha'
  rw [h] at e1
  have key : (t : ℤ) * (2 + t * M) * ((a : ℤ) * a - M * a) = t * (2 + t * M) * ((a' : ℤ) * a' - M * a') := by
    linarith
  have tpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp at hc
    · exact h0
  have hne : (t : ℤ) * (2 + t * M) ≠ 0 := by positivity
  have h2 := mul_left_cancel₀ hne key
  have h3 : ((a : ℤ) - a') * (a + a' - M) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · left; omega
  · right; omega
end GlobalTheory.SiegSep
