-- Prove2me | Theorems.hex_2e.hex_2e.Thm_PiPower_pi_change_density
-- name    : PiPower.pi_change_density
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:10.83884+00:00
-- url     : https://prove2.me/theorems/2e2e4f94-bdea-5a59-9a88-2d9630c41bff
-- title:
--   Superlogarithmically many digit changes in pi
-- statement:
--   For any base $b\ge2$, the number of changes between adjacent fractional digits of $\pi$ among the first $N$ positions, divided by $\log N$, tends to infinity.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/Main.lean#L109-L111

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.pi_change_density (b : ℕ) (hb : 2 ≤ b) :
    Tendsto (fun n : ℕ => (changeCount Real.pi b n : ℝ) / Real.log n) atTop atTop := by sorry
