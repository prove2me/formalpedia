-- Prove2me | Theorems.hex_0c.hex_7e.Thm_CollatzFrontier_syracuse_cycle_valuation_word_count_bound
-- name    : CollatzFrontier.syracuse_cycle_valuation_word_count_bound
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T18:41:18.12885+00:00
-- url     : https://prove2.me/theorems/0c7e5dfc-3ad6-569a-b16c-460fb184ff79
-- title:
--   Valuation-word counts satisfy 3^A·9^B·5^C ≤ 5^A·7^B·2^C
-- statement:
--   Let A, B, C count the states of a nontrivial Syracuse cycle whose valuation v₂(3x+1) is 1, 2, or at least 3. Multiplying the sharp pointwise bounds 3(3x+1) ≤ 10x, 9(3x+1) ≤ 28x and 5(3x+1) ≤ 16x around the cycle, then using ∏(3x+1)=2^K∏x and K ≥ A+2B+3C, yields 3^A·9^B·5^C ≤ 5^A·7^B·2^C.
-- source:
--   Exact cycle product identity plus mod-8 valuation classification and Finset counting.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle let A, B, C count states with `v₂(3x+1) = 1`, `= 2`, and `≥ 3` respectively. Then `3^A · 9^B · 5^C ≤ 5^A · 7^B · 2^C`. Derived from the exact product identity and sharp mod-8 bounds; no enumeration. -/
theorem syracuse_cycle_valuation_word_count_bound (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    3 ^ A * 9 ^ B * 5 ^ C ≤ 5 ^ A * 7 ^ B * 2 ^ C := by sorry
end CollatzFrontier
