-- Prove2me | Theorems.hex_2f.hex_b1.Thm_IntegerLattice_finite_centerpoint
-- name    : IntegerLattice.finite_centerpoint
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:44:43.338057+00:00
-- url     : https://prove2.me/theorems/2fb16845-e13b-4632-9044-377334e71c90
-- title:
--   A finite integer centerpoint for rational halfspace cuts
-- statement:
--   Every nonempty finite subset $S$ of the integer lattice in dimension $n$ that contains midpoints of same-parity pairs has a point $x$ such that every strict rational halfspace containing $x$ contains at least $|S|/2^n$ points of $S$. In particular, this applies to the lattice points remaining after cutting a bounded convex region.
-- source:
--   Finite form of the integer centerpoint bound. Basu and Oertel, Centerpoints: A Link Between Optimization and Convex Geometry (SIAM J. Optim. 2017), https://arxiv.org/abs/1511.08609. Application to the separation queries in High-Multiplicity Bin Packing, Lemma 5.

import Mathlib

namespace IntegerLattice

theorem finite_centerpoint {n : ℕ} (S : Finset (Fin n → ℤ)) (hn : S.Nonempty)
    (closed : ∀ x∈S, ∀ y∈S, (∀ i, x i%2=y i%2) → (fun i => (x i+y i)/2) ∈ S) :
    ∃ x∈S, ∀ (a : Fin n → ℚ) (b : ℚ), b < ∑ i, a i*(x i : ℚ) →
      S.card ≤ 2^n * (S.filter fun z => b < ∑ i, a i*(z i : ℚ)).card := by sorry

end IntegerLattice
