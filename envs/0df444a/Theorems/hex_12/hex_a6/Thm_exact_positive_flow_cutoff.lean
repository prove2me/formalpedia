-- Prove2me | Theorems.hex_12.hex_a6.Thm_exact_positive_flow_cutoff
-- name    : exact_positive_flow_cutoff
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:25:37.790648+00:00
-- url     : https://prove2.me/theorems/12a608e0-d958-56f0-8e09-091868131a6b
-- title:
--   Exact positive-layer cutoff for a fixed binary flow template
-- statement:
--   The minimum positive-layer scalar cutoff is 2^(r+1)−1 for the fixed template with support exponents one plus a sum of at most r powers of two, including repeated powers.
-- source:
--   Formalized research result, inventory entry P06-18.

import Definitions.hex_b6.hex_43.Def_B66P0618
open PositiveFlow Polynomial

theorem exact_positive_flow_cutoff (r : ℕ) : PositiveFlow.works r (PositiveFlow.cutoff r) ∧ (∀ q, PositiveFlow.works r q → PositiveFlow.cutoff r≤q) := by sorry
