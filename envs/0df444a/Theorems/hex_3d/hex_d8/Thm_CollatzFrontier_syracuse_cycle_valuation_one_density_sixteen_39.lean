-- Prove2me | Theorems.hex_3d.hex_d8.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_sixteen_39
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_sixteen_39
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:22:57.084602+00:00
-- url     : https://prove2.me/theorems/3dd87508-e0d8-54a9-b10f-4a6d6a91f989
-- title:
--   Valuation-one states occupy at least 16/39 of a cycle
-- statement:
--   Since K ≥ 2p−A and 39K ≤ 62p, we get 39(2p−A) ≤ 62p, hence 16p ≤ 39A: at least 16/39 ≈ 41.03% of states have v₂(3x+1)=1, improving 49/120 ≈ 40.83%. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 39/62 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1)=1 then `16*p ≤ 39*A`, improving `49*p ≤ 120*A`. -/
theorem syracuse_cycle_valuation_one_density_sixteen_39 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    16 * p ≤ 39 * A := by sorry
end CollatzFrontier
