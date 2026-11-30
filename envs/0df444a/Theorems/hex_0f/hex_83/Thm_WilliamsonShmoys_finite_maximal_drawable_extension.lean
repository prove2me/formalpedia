-- Prove2me | Theorems.hex_0f.hex_83.Thm_WilliamsonShmoys_finite_maximal_drawable_extension
-- name    : WilliamsonShmoys.finite_maximal_drawable_extension
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T17:36:03.077467+00:00
-- url     : https://prove2.me/theorems/0f8385fc-074f-452b-af9e-e2718e381e9f
-- title:
--   Finite maximal drawable supergraph extension
-- statement:
--   Every drawable simple graph on a finite ordered vertex type is contained in a drawable graph that is inclusion-maximal among drawable supergraphs on that same type. The finite family of graphs supplies a maximal element, and the original graph witnesses that the family is nonempty.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.finite_maximal_drawable_extension
    {V : Type} [Fintype V] [LinearOrder V]
    (U : SimpleGraph V)
    (hU : WilliamsonShmoys.HasPlanarDrawingOn U) :
    ∃ H : SimpleGraph V, U ≤ H ∧ WilliamsonShmoys.HasPlanarDrawingOn H ∧
      ∀ K : SimpleGraph V, H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K ≤ H := by sorry
