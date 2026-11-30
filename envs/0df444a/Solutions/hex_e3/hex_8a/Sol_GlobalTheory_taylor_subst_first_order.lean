-- Prove2me | solution 1 for GlobalTheory.taylor_subst_first_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:31:18.357105+00:00
-- url     : https://prove2.me/submissions/d940ad5f-17c9-4eee-8939-65d98901942d

import Mathlib
import Definitions.hex_c8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrder
import Theorems.hex_4a.hex_03.Thm_GlobalTheory_TaylorSubst_subst_decomp
import Theorems.hex_39.hex_35.Thm_GlobalTheory_TaylorSubst_constantCoeff_subst_eq
import Theorems.hex_cc.hex_48.Thm_GlobalTheory_TaylorSubst_X_pow_dvd_subst_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (k : Type) [Field k] (φ a b : PowerSeries k) (m : ℕ), 1 ≤ m → PowerSeries.constantCoeff a = 0 →
 PowerSeries.constantCoeff (φ.subst a : PowerSeries k) = PowerSeries.constantCoeff φ ∧
 (PowerSeries.X : PowerSeries k) ^ (m + 1) ∣ (φ.subst (a + PowerSeries.X ^ m * b) : PowerSeries k) - φ.subst a - PowerSeries.X ^ m * PowerSeries.C (PowerSeries.constantCoeff b * PowerSeries.coeff 1 φ) := by
  intro k _ φ a b m hm ha
  refine ⟨TaylorSubst.constantCoeff_subst_eq φ a ha, ?_⟩
  set ψ : PowerSeries k := PowerSeries.mk fun p => PowerSeries.coeff (p + 1) φ with hψ
  have ha' : PowerSeries.constantCoeff (a + PowerSeries.X ^ m * b) = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    simp [ha, pow_succ]
  rw [TaylorSubst.subst_decomp φ _ ha', TaylorSubst.subst_decomp φ _ ha]
  rw [← hψ]
  have hψ0 : PowerSeries.constantCoeff ψ = PowerSeries.coeff 1 φ := by
    rw [hψ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  have hA : (PowerSeries.X : PowerSeries k) ∣
      b * (ψ.subst (a + PowerSeries.X ^ m * b) : PowerSeries k)
        - PowerSeries.C (PowerSeries.constantCoeff b * PowerSeries.coeff 1 φ) := by
    rw [PowerSeries.X_dvd_iff, map_sub, map_mul, TaylorSubst.constantCoeff_subst_eq ψ _ ha',
      hψ0, PowerSeries.constantCoeff_C, sub_self]
  have hB : (PowerSeries.X : PowerSeries k) ^ m ∣
      (ψ.subst (a + PowerSeries.X ^ m * b) : PowerSeries k) - ψ.subst a :=
    TaylorSubst.X_pow_dvd_subst_sub ψ _ a m ha' ha (by simp)
  have hXa : (PowerSeries.X : PowerSeries k) ∣ a := PowerSeries.X_dvd_iff.mpr ha
  have h := dvd_add (mul_dvd_mul_left ((PowerSeries.X : PowerSeries k) ^ m) hA)
    (mul_dvd_mul hB hXa)
  rw [← pow_succ] at h
  convert h using 1
  ring
end GlobalTheory
