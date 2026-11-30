-- Prove2me | Theorems.hex_0c.hex_0a.Thm_fixed_unread_weight_guessing_minimax_limit
-- name    : fixed_unread_weight_guessing_minimax_limit
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:27:45.181785+00:00
-- url     : https://prove2.me/theorems/0c0a6e32-62f7-5b5b-8c00-5bdc8278270e
-- title:
--   The exact minimax limit for Hamming-weight guessing with a fixed unread budget
-- statement:
--   A hidden binary string has n+r coordinates. A player makes n distinct queries, possibly adaptively and with private randomization, and then guesses its total Hamming weight. For every fixed r≥1 the worst-input success probability, optimized over strategies, converges to the binomial mass at k=⌈r/2⌉ with parameter p=k/(r+1). This mass bounds every finite-n strategy from above.
-- source:
--   Formalized research result, inventory entry P02-03.

import Definitions.hex_80.hex_cc.Def_B66P0203
open scoped BigOperators
open Set
open scoped BigOperators
open Set BinomialMode GuessWeight

theorem fixed_unread_weight_guessing_minimax_limit (r : ℕ) (hr : 0<r) : (∀ (n : ℕ) (T : ReadTree r n),∃ x : Bits (r+n),T.score x≤switchMass r (BinomialMode.center r)) ∧ (∀ ε : ℝ,0<ε → ∃ n₀ : ℕ,∀ n≥n₀,∃ T : ReadTree r n, ∀ x : Bits (r+n),switchMass r (BinomialMode.center r)-ε≤T.score x) := by sorry
