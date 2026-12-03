-- Prove2me | Theorems.hex_21.hex_e1.Thm_CollatzFrontier_syracuse_cycle_deep_count_gap_two
-- name    : CollatzFrontier.syracuse_cycle_deep_count_gap_two
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T18:51:24.596175+00:00
-- url     : https://prove2.me/theorems/21e1c7cc-0f51-5a26-afd5-1a2291616497
-- title:
--   Deep states trail valuation-one states by two
-- statement:
--   For a nontrivial Syracuse cycle with A ≥ 3 valuation-one states, the number C of deep (v₂ ≥ 3) states satisfies C + 2 ≤ A. The word inequality gives 3^A·5^C ≤ 5^A·2^C; combined with C < A, the only remaining tight case is A = C+1, which collapses to 3^(C+1) ≤ 5·2^C and is false for C ≥ 2 (induction: 27 > 20, and multiplying the left by 3 versus the right by 2 preserves the inequality).
-- source:
--   Refinement of the valuation-one outnumbers deep corollary.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if at least three states have `v₂(3x+1) = 1`, then the number C of states with `v₂(3x+1) ≥ 3` satisfies `C + 2 ≤ A`. Refines `C < A`; no enumeration. -/
theorem syracuse_cycle_deep_count_gap_two (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hA3 : 3 ≤ (Finset.filter (fun i => (3 * syracuseStep^[i] m + 1).factorization 2 = 1) (Finset.range p)).card)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    C + 2 ≤ A := by sorry
end CollatzFrontier
