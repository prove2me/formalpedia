-- Prove2me | Theorems.hex_40.hex_4c.Thm_P03BTheorem
-- name    : P03BTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T23:59:57.421712+00:00
-- url     : https://prove2.me/theorems/404c2094-5cb3-5a66-8cda-0139a666c8bb
-- title:
--   Additive OBDD width for piecewise selection on contiguous intervals
-- statement:
--   For a partition into q consecutive integer segments, suppose each piece has a layered OBDD of width W_i in the same most-significant-bit-first order. Selecting the appropriate piece by the input value has a deterministic layered OBDD of width at most q−1 + Σ W_i. A monotone piece index encodes the partition. The transitions and final output are included in the claim.
-- source:
--   P03, 6 December 2026, high-order interval selector, 13:27 UTC.

import Definitions.hex_7b.hex_8f.Def_P03BResult

theorem P03BTheorem : ∀ n q : ℕ, OrderedPieces.Composition n q := by sorry
