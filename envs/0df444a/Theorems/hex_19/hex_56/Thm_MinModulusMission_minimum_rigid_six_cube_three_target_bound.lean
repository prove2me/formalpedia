-- Prove2me | Theorems.hex_19.hex_56.Thm_MinModulusMission_minimum_rigid_six_cube_three_target_bound
-- name    : MinModulusMission.minimum_rigid_six_cube_three_target_bound
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T09:08:04.765544+00:00
-- url     : https://prove2.me/theorems/19567619-6516-40fc-94fa-346d015ce342
-- title:
--   A minimum-rigid six-cube with fewer than three doubled targets has modulus at least 72
-- statement:
--   Let $q>0$ and let $z_1,\ldots,z_6\in\mathbb Z/q\mathbb Z$ be minimum rigid: if nonnegative integers $k_i$ have $\sum k_i\le6$ and $\sum k_i z_i=\sum z_i$, then all $k_i=1$. Assume fewer than three indices $c$ are doubled targets, meaning that $2z_a=z_c$ for some index $a$. Then
--   $$q\ge72.$$
--   This excludes both remaining subcritical quotient moduli, 70 and 71, for an affine three-cycle in a valid nine-tuple. The conclusion applies to every six-tuple satisfying the hypotheses, without a primitivity, unit-coordinate, or lifting assumption.
-- source:
--   The aggregate doubled-atom count gives q at least 70. Cubic parity excludes 70 and injectivity of doubling excludes 71.

import Mathlib
open Finset
open scoped Classical

theorem MinModulusMission.minimum_rigid_six_cube_three_target_bound (q : ℕ) (hq : 0 < q) (z : Fin 6 → ZMod q)
    (hmin : ∀ k : Fin 6 → ℕ, (∑ i, k i) ≤ 6 →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (ht : (Finset.univ.filter (fun c : Fin 6 => ∃ a, 2 • z a = z c)).card < 3) :
    72 ≤ q := by sorry
