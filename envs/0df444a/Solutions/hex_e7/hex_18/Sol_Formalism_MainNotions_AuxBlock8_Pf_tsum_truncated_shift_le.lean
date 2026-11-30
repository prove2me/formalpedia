-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.tsum_truncated_shift_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:35:10.497692+00:00
-- url     : https://prove2.me/submissions/cc070527-bd04-4fa8-b2a8-eea41a60ce20

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Theorems.hex_af.hex_a7.Thm_Formalism_MainNotions_AuxBlock8_Pf_summable_if_of_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (p y c A : ℝ) (hp : 2 ≤ p) (hc : 0 ≤ c) (hy : 2 * c ≤ y) (hyA : y ≤ A) (hA : 1 ≤ A)
    (w w' : ℕ → ℝ) (hw : ∀ e, 1 ≤ w e) (hw0 : ∀ e, 0 ≤ w' e) (hw' : ∀ e, w' e ≤ w e + c)
    (Q : ℕ → Prop) [DecidablePred Q] (hQ : ∀ e, Q e → Odd e) :
    ∑' e : ℕ, (if Q e then max 0 (y / p ^ e - w e) else 0) - 3 * c * Real.logb p A ≤
      ∑' e : ℕ, (if Q e then max 0 ((y - 2 * c) / p ^ e - w' e) else 0) := by
  classical
  have hy0 : 0 ≤ y := by linarith
  set M : ℕ := ⌊Real.logb p A⌋₊ with hM
  have hlog : 0 ≤ Real.logb p A := Real.logb_nonneg (by linarith) hA
  have hpe : ∀ e : ℕ, 0 ≤ y / p ^ e := fun e => div_nonneg hy0 (by positivity)
  have hpe' : ∀ e : ℕ, 0 ≤ (y - 2 * c) / p ^ e := fun e => div_nonneg (by linarith) (by positivity)
  have sF : Summable (fun e : ℕ => if Q e then max 0 (y / p ^ e - w e) else 0) :=
    summable_if_of_le p y hp _ Q (fun e => le_max_left _ _)
      (fun e => max_le (hpe e) (by have := hw e; linarith))
  have sG : Summable (fun e : ℕ => if Q e then max 0 ((y - 2 * c) / p ^ e - w' e) else 0) :=
    summable_if_of_le p (y - 2 * c) hp _ Q (fun e => le_max_left _ _)
      (fun e => max_le (hpe' e) (by have := hw0 e; linarith))
  have sH : Summable (fun e : ℕ => if e ∈ Finset.Icc 1 M then 3 * c else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 M) (fun e he => if_neg he)
  have hH : ∑' e : ℕ, (if e ∈ Finset.Icc 1 M then 3 * c else 0) ≤ 3 * c * Real.logb p A := by
    rw [tsum_eq_sum (s := Finset.Icc 1 M) (fun e he => if_neg he)]
    rw [Finset.sum_congr rfl (fun e he => if_pos he), Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have h1 : ((M + 1 - 1 : ℕ) : ℝ) ≤ Real.logb p A := by
      rw [Nat.add_sub_cancel]
      exact Nat.floor_le hlog
    nlinarith
  have hterm : ∀ e : ℕ, (if Q e then max 0 (y / p ^ e - w e) else 0) ≤
      (if Q e then max 0 ((y - 2 * c) / p ^ e - w' e) else 0) +
        (if e ∈ Finset.Icc 1 M then 3 * c else 0) := by
    intro e
    have h3c : (0 : ℝ) ≤ (if e ∈ Finset.Icc 1 M then 3 * c else 0) := by
      split_ifs
      · linarith
      · exact le_rfl
    by_cases h : Q e
    · rw [if_pos h, if_pos h]
      by_cases hpos : y / p ^ e ≤ w e
      · rw [max_eq_left (by linarith)]
        exact add_nonneg (le_max_left _ _) h3c
      · push_neg at hpos
        have hpp : (0 : ℝ) < p ^ e := by positivity
        have h1 : 1 < y / p ^ e := lt_of_le_of_lt (hw e) hpos
        have h2 : p ^ e < y := by rwa [lt_div_iff₀ hpp, one_mul] at h1
        have h3 : (e : ℝ) ≤ Real.logb p A := by
          rw [Real.le_logb_iff_rpow_le (by linarith) (by linarith), Real.rpow_natCast]
          linarith
        have h4 : e ∈ Finset.Icc 1 M := by
          rw [Finset.mem_Icc]
          refine ⟨?_, Nat.le_floor h3⟩
          obtain ⟨k, hk⟩ := hQ e h
          omega
        rw [if_pos h4, max_eq_right (by linarith)]
        have h5 : 2 * c / p ^ e ≤ 2 * c := div_le_self (by linarith) (one_le_pow₀ (by linarith))
        have h6 : (y - 2 * c) / p ^ e = y / p ^ e - 2 * c / p ^ e := sub_div _ _ _
        have h7 := hw' e
        have h8 : (y - 2 * c) / p ^ e - w' e ≤ max 0 ((y - 2 * c) / p ^ e - w' e) := le_max_right _ _
        linarith
    · rw [if_neg h, if_neg h]
      linarith
  have := Summable.tsum_le_tsum hterm sF (sG.add sH)
  rw [sG.tsum_add sH] at this
  linarith
end Formalism.MainNotions.AuxBlock8.Pf
