-- Prove2me | Theorems.hex_3b.hex_61.Thm_CollatzFrontier_syracuse_odd_preimages_unbounded
-- name    : CollatzFrontier.syracuse_odd_preimages_unbounded
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T18:01:33.220847+00:00
-- url     : https://prove2.me/theorems/3b6185a9-dc78-5d89-a68b-9acbe90501a4
-- title:
--   Odd Syracuse preimages are unbounded above
-- statement:
--   Every odd integer not divisible by 3 has odd Syracuse preimages arbitrarily far above any given bound: take v = 2B+4 when m ≡ 1 mod 3 and v = 2B+5 when m ≡ 2 mod 3, then n = (2^v m - 1)/3 is an odd preimage with n > B.
-- source:
--   Structural consequence of the Syracuse preimage characterization.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- For an odd `m` not divisible by 3, and every bound `B`, there is an odd `n > B` with `syracuseStep n = m`. Finite construction using `n = (2^v*m - 1)/3` with `v = 2B+4` or `2B+5`; no enumeration. -/
theorem syracuse_odd_preimages_unbounded (m : ℕ) (hmodd : Odd m) (hm3 : m % 3 ≠ 0) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ Odd n ∧ syracuseStep n = m := by sorry
end CollatzFrontier
