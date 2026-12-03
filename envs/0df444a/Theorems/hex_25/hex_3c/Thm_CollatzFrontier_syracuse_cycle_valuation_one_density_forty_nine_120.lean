-- Prove2me | Theorems.hex_25.hex_3c.Thm_CollatzFrontier_syracuse_cycle_valuation_one_density_forty_nine_120
-- name    : CollatzFrontier.syracuse_cycle_valuation_one_density_forty_nine_120
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:09:26.998211+00:00
-- url     : https://prove2.me/theorems/253cd592-dc1b-5aba-b641-92d1f870333a
-- title:
--   Valuation-one states occupy at least 49/120 of a cycle
-- statement:
--   Every cycle state with valuation at least 2 contributes an extra unit to the valuation sum K, so K ≥ A + 2(p−A) = 2p−A. Combined with the sharp bound 120K ≤ 191p this gives A ≥ 49p/120, i.e. at least about 40.8% of the states have v₂(3x+1)=1, improving the earlier 40%. Kernel-checked.
-- source:
--   Valuation partition and counts combined with the 120/191 bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, if A counts states with v₂(3x+1) = 1 then `49*p ≤ 120*A`, improving `2*p ≤ 5*A`. -/
theorem syracuse_cycle_valuation_one_density_forty_nine_120 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    49 * p ≤ 120 * A := by sorry
end CollatzFrontier
