-- Prove2me | solution 1 for NesterovODE.GenScheme.z_identity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:49:53.628011+00:00
-- url     : https://prove2.me/submissions/7d8cb601-ffd9-40bb-9f58-abd9bcbeae48

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Definitions.hex_e9.hex_0f.Def_ThreeOpSplitting_ConvexRates_Problem
import Definitions.hex_f6.hex_66.Def_NesterovFB_Rates_Algorithm
import Definitions.hex_f1.hex_6f.Def_NesterovODE_GenScheme_Run

set_option autoImplicit false

open InnerProductSpace NesterovFB.Rates ThreeOpSplitting.ConvexRates
open NesterovODE.GenScheme

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → ℝ) (s r : ℝ) (P : H → H) (x : ℕ → H)
    (hs : 0 < s) (hr : 3 < r)
    (hrun : IsGenNesterovRun Φ P r s x) :
    ∀ k : ℕ, 1 ≤ k →
      zSeq r x (k - 1) - (s * ((k : ℝ) + r - 2) / (r - 1)) • gradMap Φ P s (extrap r x (k - 1))
        = zSeq r x k := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk))
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hr0 : r - 1 ≠ 0 := by linarith
  have hj0 : (j : ℝ) + r - 1 ≠ 0 := by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hc : (s * (((j : ℝ) + 1) + r - 2) / (r - 1)) * (1 / s) =
      ((j : ℝ) + r - 1) / (r - 1) := by
    field_simp [hs0, hr0, hj0]
    <;> ring
  have hcb : (((j : ℝ) + r - 1) / (r - 1)) *
      (((j : ℝ) - 1) / ((j : ℝ) + r - 1)) = ((j : ℝ) - 1) / (r - 1) := by
    field_simp [hs0, hr0, hj0]
  have hc1 : ((j : ℝ) + r - 1) / (r - 1) = 1 + (j : ℝ) / (r - 1) := by
    field_simp [hs0, hr0, hj0]
    <;> ring
  have hgrad : gradMap Φ P s (extrap r x j) =
      (1 / s) • (extrap r x j - x (j + 1)) := by
    rw [gradMap, ← hrun j]
  have hz : zSeq r x j =
      (((j : ℝ) + r - 1) / (r - 1)) • extrap r x j -
        ((j : ℝ) / (r - 1)) • x j := by
    dsimp only [zSeq, extrap]
    rw [smul_add, smul_smul, hcb, hc1]
    module
  have hzn : zSeq r x j.succ =
      (((j : ℝ) + r - 1) / (r - 1)) • x j.succ -
        ((j : ℝ) / (r - 1)) • x j := by
    simp only [zSeq, Nat.cast_succ, Nat.succ_sub_one, add_sub_cancel_right]
    rw [hc1]
    module
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  rw [hgrad, smul_smul, hc, hz, hzn, smul_sub]
  module

#print axioms solution
