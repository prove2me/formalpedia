-- Prove2me | Theorems.hex_0f.hex_47.Thm_CollatzFrontier_syracuse_cycle_min_predecessor_mod_four
-- name    : CollatzFrontier.syracuse_cycle_min_predecessor_mod_four
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T18:05:04.255475+00:00
-- url     : https://prove2.me/theorems/0f478ac4-a0b3-5738-831c-fb3e9db83121
-- title:
--   The step entering a cycle minimum has valuation at least two
-- statement:
--   For a minimum m of a nontrivial Syracuse cycle, the predecessor x with T(x) = m satisfies x ≥ m. Since a valuation-one step would send x to (3x+1)/2 > x for x > 1, the entering step must have v₂(3x+1) ≥ 2, i.e. x ≡ 1 mod 4.
-- source:
--   Structural corollary of the exact Syracuse factorisation identity and the minimum property.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- If the orbit from an odd `m != 1` never drops below `m`, and returns to `m` at step `i > 0`, then the predecessor `syracuseStep^[i-1] m` has `2 <= v2(3x+1)` and hence `x % 4 = 1`. In particular the step entering a cycle minimum is a descent-class step. Structural, no enumeration. -/
theorem syracuse_cycle_min_predecessor_mod_four (m p i : ℕ) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ k : ℕ, m ≤ syracuseStep^[k] m)
    (hi : 0 < i) (hpred : syracuseStep^[i] m = m) :
    2 ≤ (3 * syracuseStep^[i - 1] m + 1).factorization 2 ∧
    (syracuseStep^[i - 1] m) % 4 = 1 := by sorry
end CollatzFrontier
