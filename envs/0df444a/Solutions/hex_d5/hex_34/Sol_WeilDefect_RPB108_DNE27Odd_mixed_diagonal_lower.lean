-- Prove2me | solution 1 for WeilDefect.RPB108.DNE27Odd.mixed_diagonal_lower
-- status  : ACCEPTED   (prove)
-- author  : @waitingintime
-- created : 2026-10-11T03:23:26.1003+00:00
-- url     : https://prove2.me/submissions/cd58bead-ca93-4cf6-90b2-9e8c1658ee94

import Theorems.hex_58.hex_88.Thm_WeilDefect_RPB108_DNE27Odd_threeLower_identity
import Theorems.hex_4a.hex_38.Thm_WeilDefect_RPB108_DNE27Odd_paid_mixed_lower
import Theorems.hex_e0.hex_62.Thm_WeilDefect_RPB108_DNE27Odd_retained_energy_nonneg
import Definitions.hex_7c.hex_2a.Def_RPB108_DNE27MixedEnergy_Odd
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open WeilDefect.RPB108 WeilDefect.RPB108.DNE27Odd
theorem solution (z : Fin 4 → ℂ) :
    (∑ i, lower i*‖z i‖^2) ≤
      nativeLow*‖z 0‖^2-2*mixedUpper*(‖z 0‖*Real.sqrt (retainedEnergy z)) +
        retainedEnergy z := by
  have hp := paid_mixed_lower ‖z 0‖ (Real.sqrt (retainedEnergy z))
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
    Real.sq_sqrt (retained_energy_nonneg z)] at hp
  have hs : (∑ i, lower i*‖z i‖^2) = lowLower*‖z 0‖^2+theta*retainedEnergy z := by
    simp [lower, retainedEnergy, Fin.sum_univ_succ, threeLower_identity]
    ring
  exact hs.trans_le hp
