-- Prove2me | Theorems.hex_16.hex_82.Thm_CollatzFrontier_syracuse_cycle_valuation_two_bound_998_1407
-- name    : CollatzFrontier.syracuse_cycle_valuation_two_bound_998_1407
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T09:53:40.042149+00:00
-- url     : https://prove2.me/theorems/1682d922-0b3e-586d-8e4f-73b7832fd104
-- title:
--   Valuation-two states satisfy 998B ≤ 1407A
-- statement:
--   Expanding K ≥ A+2B+3C and p = A+B+C into 2405K ≤ 3812p gives 1407A ≥ 998B + 3403C, hence 998B ≤ 1407A: B/A ≤ 1407/998 ≈ 1.40982, improving 557/395 ≈ 1.41013. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 2405/3812 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 and B those with v₂(3x+1)=2, then `998*B ≤ 1407*A`, improving `395*B ≤ 557*A`. -/
theorem syracuse_cycle_valuation_two_bound_998_1407 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    998 * B ≤ 1407 * A := by sorry
end CollatzFrontier
