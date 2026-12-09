-- Prove2me | solution 1 for Noba2021.Bridges.discountedTwoExitOrder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:12:41.539008+00:00
-- url     : https://prove2.me/submissions/71ea915d-183e-47a1-ac7e-2aa1c652a10c

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open Noba2021
open scoped NNReal
set_option autoImplicit false

theorem solution (q : ℝ) (hq : 0 ≤ q) :
    (Antitone (disc q)) ∧ (∀ t, 0 ≤ disc q t ∧ disc q t ≤ 1) ∧
    (∀ a b c d : WithTop ℝ≥0, a ≤ b → d ≤ c →
      (if b < d then disc q b else 0) ≤ (if a < c then disc q a else 0)) := by
  classical
  have hn (t : WithTop ℝ≥0) : 0 ≤ disc q t := by
    unfold disc
    split
    · simp
    · exact (Real.exp_pos _).le
  have hd : Antitone (disc q) := by
    intro a b hab
    cases b using WithTop.recTopCoe with
    | top => simpa [disc] using hn a
    | coe b =>
      cases a using WithTop.recTopCoe with
      | top => exact (WithTop.coe_ne_top (top_le_iff.mp hab)).elim
      | coe a =>
        have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        simp only [disc, WithTop.coe_ne_top, if_false, WithTop.untopD_coe, Real.exp_le_exp]
        exact mul_le_mul_of_nonpos_left hab' (neg_nonpos.mpr hq)
  refine ⟨hd, ?_, ?_⟩
  · intro t
    refine ⟨hn t, ?_⟩
    cases t using WithTop.recTopCoe with
    | top => simp [disc]
    | coe t =>
      simp only [disc, WithTop.coe_ne_top, if_false, WithTop.untopD_coe]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.coe_nonneg)
  · intro a b c d hab hdc
    by_cases h : b < d
    · rw [if_pos h, if_pos (hab.trans_lt (h.trans_le hdc))]
      exact hd hab
    · rw [if_neg h]
      split
      · exact hn a
      · rfl
