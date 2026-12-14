-- Prove2me | solution 1 for BuenoPerez2026.tau_irrational
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:06:00.71614+00:00
-- url     : https://prove2.me/submissions/15e70134-c8f1-46fd-8948-9119fd7e30f8

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution (n : ℕ) (hn : 4 ≤ n) : Irrational (tau n) := by
  have hns : ¬IsSquare ((n - 2) ^ 2 + 4) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
    simp only [show m+2-2 = m by omega]
    rintro ⟨r, hr⟩
    have h1 : m < r := by
      by_contra h; push Not at h; nlinarith [Nat.mul_le_mul h h]
    have h2 : r < m+1 := by
      by_contra h; push Not at h; nlinarith [Nat.mul_le_mul h h]
    omega
  have hN : Irrational (Real.sqrt (((n:ℝ)-2)^2+4)) := by
    have : ((n:ℝ)-2)^2+4 = (((n-2)^2+4 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ n)]; ring
    rw [this, irrational_sqrt_natCast_iff]; exact hns
  rintro ⟨q, hq⟩
  apply hN
  refine ⟨n - 2*q, ?_⟩
  unfold tau at hq
  push_cast; linarith


