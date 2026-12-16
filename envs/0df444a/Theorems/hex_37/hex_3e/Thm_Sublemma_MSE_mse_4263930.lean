-- Prove2me | Theorems.hex_37.hex_3e.Thm_Sublemma_MSE_mse_4263930
-- name    : Sublemma.MSE.mse_4263930
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:18:48.26327+00:00
-- url     : https://prove2.me/theorems/373ed7c1-0f33-5d64-a743-0dc4114e5b87
-- title:
--   An integer gap bound for a difference of products
-- statement:
--   If $t$ is a positive integer and the integer $m$ lies strictly between $2^r$ and $t$ for $r\ge0$, prove $m^2-2^rt\le m\lvert2^r-t\rvert-(m+\min(2^r,t))$.
-- source:
--   https://math.stackexchange.com/questions/4263930

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.MSE
theorem mse_4263930 : ∀ (m t : ℤ) (r : ℕ) (ht : 0 < t) (hm : min ((2 : ℤ)^r) t < m ∧ m < max ((2 : ℤ)^r) t),
    m^2 - 2^r*t ≤ m*|2^r-t| - (m + min (2^r) t) := by sorry
end Sublemma.MSE
