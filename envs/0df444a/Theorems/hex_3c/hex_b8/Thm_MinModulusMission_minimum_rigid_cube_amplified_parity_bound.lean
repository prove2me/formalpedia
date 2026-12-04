-- Prove2me | Theorems.hex_3c.hex_b8.Thm_MinModulusMission_minimum_rigid_cube_amplified_parity_bound
-- name    : MinModulusMission.minimum_rigid_cube_amplified_parity_bound
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T10:16:13.906203+00:00
-- url     : https://prove2.me/theorems/3cb8233e-60ab-4d1b-bbac-9f1fbd1416b9
-- title:
--   Amplified doubled-atom growth from an even total or a distinguished odd atom
-- statement:
--   Let $G$ be a finite cyclic additive group, let $K\ge5$, and let $z_1,\ldots,z_K\in G$ be minimum rigid: the only nonnegative multiplicity vector of total weight at most $K$ representing the full sum is the all-ones vector. Suppose fewer than $m$ indices $c$ are doubled targets, meaning $2z_a=z_c$ for some index $a$. Let $\chi:G\to\mathbb Z/2\mathbb Z$ be an additive homomorphism with at least one odd atom.
--
--   Assume at least one of the following: the full sum is even; exactly one atom is odd; or some odd atom has double zero. Then
--   $$|G|\ge2^K+4\max(K-m,0).$$
--   This doubles the extra term in the basic reflected doubled-atom bound. The three parity alternatives are explicit sufficient hypotheses. No injectivity of doubling or lower bound on additive orders is assumed.

import Mathlib
open Finset
open scoped Classical

theorem MinModulusMission.minimum_rigid_cube_amplified_parity_bound (G : Type) [AddCommGroup G] [Fintype G] [IsAddCyclic G]
    (K m : ℕ) (hK : 5 ≤ K) (z : Fin K → G)
    (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (ht : (Finset.univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2) (hp : ∃ a, χ (z a) = 1)
    (hcase : χ (∑ i,z i) = 0 ∨
      (∃ a, χ (z a) = 1 ∧ ∀ b, χ (z b) = 1 → b = a) ∨
      (∃ a, χ (z a) = 1 ∧ 2 • z a = 0)) :
    2^K + 4*(K-m) ≤ Fintype.card G := by sorry
