-- Prove2me | solution 1 for CortildKetels2026.rate_vs_sc
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:05:11.054272+00:00
-- url     : https://prove2.me/submissions/bbdf467e-c051-41f7-8ad9-966fd189d96e

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace Gradient
open CortildKetels2026

namespace CortildKetels2026

theorem rate_vs_sc_arch (L μ γ : ℝ) (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ) (hγL : γ * L < 2) :
    max (1 - γ * μ) (γ * L - 1) ^ 2 ≤ gdRate L μ γ ∧
    (γ * L ≤ 1 ∨ 2 - μ / L ≤ γ * L → gdRate L μ γ = max (1 - γ * μ) (γ * L - 1) ^ 2) := by
  have hL : 0 < L := hμ.trans hμL
  set a := γ * L with ha
  have hgm : γ * μ = a * (μ / L) := by rw [ha]; field_simp
  set r := μ / L with hr
  have hr0 : 0 < r := div_pos hμ hL
  have hr1 : r < 1 := (div_lt_one hL).2 hμL
  rw [hgm]
  have ha0 : 0 < a := mul_pos hγ hL
  unfold gdRate
  rw [← ha, hgm, ← hr]
  constructor
  · split_ifs with h1 h2
    · have : max (1 - a * r) (a - 1) = 1 - a * r := max_eq_left (by nlinarith)
      rw [this]
    · rcases le_total (1 - a * r) (a - 1) with h | h
      · rw [max_eq_right h]
        nlinarith [mul_nonneg (mul_nonneg ha0.le (show 0 ≤ 2 - r - a by linarith)) (show 0 ≤ 1 - r by linarith)]
      · rw [max_eq_left h]
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha0.le hr0.le) (show 0 ≤ a - 1 by linarith)) (show 0 ≤ 1 - r by linarith)]
    · have : max (1 - a * r) (a - 1) = a - 1 := max_eq_right (by nlinarith)
      rw [this]; nlinarith
  · intro hreg
    split_ifs with h1 h2
    · rw [max_eq_left (by nlinarith)]
    · rcases hreg with h | h
      · exact absurd h h1
      · have hae : a = 2 - r := le_antisymm h2 h
        rw [max_eq_right (by nlinarith), hae]; ring
    · rw [max_eq_right (by nlinarith)]; ring

end CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open CortildKetels2026 in
theorem solution (L μ γ : ℝ) (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ) (hγL : γ * L < 2) :
    max (1 - γ * μ) (γ * L - 1) ^ 2 ≤ gdRate L μ γ ∧
    (γ * L ≤ 1 ∨ 2 - μ / L ≤ γ * L → gdRate L μ γ = max (1 - γ * μ) (γ * L - 1) ^ 2) := by
  apply CortildKetels2026.rate_vs_sc_arch <;> assumption
