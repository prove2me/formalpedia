-- Prove2me | Theorems.hex_29.hex_b3.Thm_PiPower_fractionalDigit_bounds
-- name    : PiPower.fractionalDigit_bounds
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:34:03.233559+00:00
-- url     : https://prove2.me/theorems/29b35b72-b622-508a-b885-34896076e657
-- title:
--   Range of the digits extracted by successive truncation
-- statement:
--   For $b\ge2$ and real $x$, the digit extracted by subtracting successive base-$b$ truncations is an integer from $0$ through $b-1$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchDigitChanges.lean#L23-L39

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.fractionalDigit_bounds (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    0 ≤ fractionalDigit x b n ∧ fractionalDigit x b n < b := by sorry
