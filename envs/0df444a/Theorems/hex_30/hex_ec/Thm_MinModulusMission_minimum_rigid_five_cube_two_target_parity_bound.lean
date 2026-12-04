-- Prove2me | Theorems.hex_30.hex_ec.Thm_MinModulusMission_minimum_rigid_five_cube_two_target_parity_bound
-- name    : MinModulusMission.minimum_rigid_five_cube_two_target_parity_bound
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T10:23:54.136904+00:00
-- url     : https://prove2.me/theorems/30ecdafb-f0c1-4caf-aded-3e6cb9adc00c
-- title:
--   Parity reduction for minimum-rigid five-tuples with fewer than two doubled targets
-- statement:
--   Let $q>0$ and let $z_1,\ldots,z_5\in\mathbb Z/q\mathbb Z$ be minimum rigid: the only nonnegative multiplicity vector of total weight at most five representing $\sum_i z_i$ is the all-ones vector. Assume fewer than two indices $c$ are doubled targets, meaning $2z_a=z_c$ for some index $a$. Then
--   $$q\ge40.$$
--   If $q=40$, exactly three of the five atoms have odd representatives.
--
--   This narrows the quotient problem for an affine two-cycle in dimension seven. Modulus 40 with three odd atoms, and modulus 41, remain unexcluded; this theorem does not establish the required quotient bound $q\ge42$.

import Mathlib
open Finset
open scoped Classical

theorem MinModulusMission.minimum_rigid_five_cube_two_target_parity_bound (q : ℕ) (hq : 0 < q) (z : Fin 5 → ZMod q)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i = 1)
    (ht : (Finset.univ.filter (fun c : Fin 5 => ∃ a, 2 • z a = z c)).card < 2) :
    40 ≤ q ∧ (q = 40 →
      (Finset.univ.filter (fun i : Fin 5 => (z i).val % 2 = 1)).card = 3) := by sorry
