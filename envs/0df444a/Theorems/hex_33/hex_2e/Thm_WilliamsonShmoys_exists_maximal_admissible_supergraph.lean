-- Prove2me | Theorems.hex_33.hex_2e.Thm_WilliamsonShmoys_exists_maximal_admissible_supergraph
-- name    : WilliamsonShmoys.exists_maximal_admissible_supergraph
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T00:05:04.199371+00:00
-- url     : https://prove2.me/theorems/332e6d1b-052c-476b-a376-b2dc5ae0361c
-- title:
--   Maximal extension in a finite graph family
-- statement:
--   For any property of simple graphs on a finite linearly ordered vertex type, every graph satisfying the property has a supergraph satisfying it that is inclusion-maximal among such supergraphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.exists_maximal_admissible_supergraph
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (P : SimpleGraph V → Prop)
    (hP : P G) :
    ∃ H : SimpleGraph V,
      G ≤ H ∧
      P H ∧
      ∀ K : SimpleGraph V, H ≤ K → P K → K = H := by
  sorry
