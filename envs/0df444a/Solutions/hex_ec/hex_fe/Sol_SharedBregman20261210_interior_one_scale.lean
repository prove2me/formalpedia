-- Prove2me | solution 1 for SharedBregman20261210.interior_one_scale
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-12-10T20:34:25.655841+00:00
-- url     : https://prove2.me/submissions/a0b087c6-e800-4473-8874-409874281217
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Theorems.hex_b1.hex_3d.Thm_SharedBregman20261210_forced_interior_contact
import Theorems.hex_36.hex_76.Thm_SharedBregman20261210_center_suffices

open SharedBregman20261210

theorem solution : InteriorCriterion := by
  intro lower upper penalty u hPenalty ho hu
  dsimp
  constructor
  · constructor
    · rintro ⟨p, c, hv⟩
      have hpc := forced_interior_contact lower upper penalty u hPenalty ho hu p c hv
      have hp : p = (tangentParameters lower upper u).1 := congrArg Prod.fst hpc
      have hrate := (hv.2.2.2 0 (by norm_num [domain])).2
      have h0 : 0 < p + penalty := add_pos hv.1 hPenalty
      simp only [harmonic, entropyPenalty, mul_zero, sub_zero, div_one] at hrate
      have hleft := (abs_le.mp ((div_le_iff₀ h0).1 hrate)).1
      rw [← hp]
      unfold centerResidual
      nlinarith only [hleft]
    · intro hc
      exact ⟨_, _, center_suffices lower upper penalty u hPenalty ho hu hc⟩
  · exact forced_interior_contact lower upper penalty u hPenalty ho hu
