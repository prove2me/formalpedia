-- Prove2me | solution 1 for PiPower.pi_no_constant_digit_block
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:03:51.946335+00:00
-- url     : https://prove2.me/submissions/f6ee01e9-4b46-40c3-b54a-3e4d13382942

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_62.hex_16.Thm_PiNormality_RestrictedComparison_pi_power_denominator_lower_bound
import Theorems.hex_9d.hex_5c.Thm_PiNormality_SmoothDenominators_scaled_lower_bound
import Theorems.hex_7e.hex_bc.Thm_PiPower_no_constant_digit_block
/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
namespace Nat



variable {n p : ℕ}



end Nat

open Filter

namespace PiPower



















private theorem scaled_bound (b : ℕ) (hb : 2 ≤ b) : ScaledBound Real.pi b := by
  intro v hv
  simpa [Nat.cast_sub (show 1 ≤ b by omega)] using
    PiNormality.SmoothDenominators.scaled_lower_bound
      PiNormality.RestrictedComparison.pi_power_denominator_lower_bound
      hb (c := b - 1) (by omega) hv









end PiPower
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution (b : ℕ) (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ¬ ∀ j < ⌊(1+ε)*n⌋₊ - n,
      fractionalDigit Real.pi b (n+j) = fractionalDigit Real.pi b n :=
  no_constant_digit_block hb (scaled_bound b hb) hε
