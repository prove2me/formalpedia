-- Prove2me | Theorems.hex_1e.hex_b6.Thm_MinModulusMission_minimum_rigid_cube_parity_reflection_count
-- name    : MinModulusMission.minimum_rigid_cube_parity_reflection_count
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T10:15:48.717485+00:00
-- url     : https://prove2.me/theorems/1eb64961-aab1-4354-a5e2-91234994e77d
-- title:
--   Reflection counting inside one parity class of a minimum-rigid cube
-- statement:
--   Let $G$ be a finite abelian group and let $z_1,\ldots,z_K$ be minimum rigid: the only nonnegative multiplicity vector of total weight at most $K$ representing $\sum_i z_i$ is the all-ones vector. Let $C$ be the set of subset sums, and let $E_t$ be the values outside $C$ representable using at most $t$ atoms, with repetition. Let $\chi:G\to\mathbb Z/2\mathbb Z$ be an additive homomorphism with $\chi(z_a)=1$ for some atom.
--
--   Suppose $r+s\le K$, $D\subseteq E_r$ consists of even values, and $E\subseteq E_s$ consists of values of parity $\chi(\sum_i z_i)$. Then
--   $$|G|\ge2^K+2(|D|+|E|).$$
--   This estimates the capacity of a single parity class and can be stronger than counting both reflected families in the whole group. The group need not be cyclic.

import Mathlib
open Finset
open scoped Classical

theorem MinModulusMission.minimum_rigid_cube_parity_reflection_count (G : Type) [AddCommGroup G] [Fintype G]
    (K : ℕ) (z : Fin K → G)
    (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (χ : G →+ ZMod 2) (a : Fin K) (ha : χ (z a) = 1)
    (r s : ℕ) (hrs : r+s ≤ K) (D E : Finset G)
    (hD : D ⊆ (fun r => (Finset.univ.filter (fun x : G => ∃ k : Fin K → ℕ,
      (∑ i, k i) ≤ r ∧ (∑ i, k i • z i) = x)) \
      (Finset.univ.image (fun S : Finset (Fin K) => ∑ i ∈ S, z i))) r)
    (hE : E ⊆ (fun r => (Finset.univ.filter (fun x : G => ∃ k : Fin K → ℕ,
      (∑ i, k i) ≤ r ∧ (∑ i, k i • z i) = x)) \
      (Finset.univ.image (fun S : Finset (Fin K) => ∑ i ∈ S, z i))) s)
    (hDp : ∀ x ∈ D, χ x = 0)
    (hEp : ∀ x ∈ E, χ x = χ (∑ i,z i)) :
    2^K + 2*(D.card+E.card) ≤ Fintype.card G := by sorry
