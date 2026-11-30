-- Prove2me | Theorems.hex_47.hex_18.Thm_WilliamsonShmoys_exists_maximal_planar_supergraph__p2m_754c9e67_063f_454f_af82_f5a72bd27cdb_a1
-- name    : WilliamsonShmoys.exists_maximal_planar_supergraph__p2m_754c9e67_063f_454f_af82_f5a72bd27cdb_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T06:53:14.911317+00:00
-- url     : https://prove2.me/theorems/471834c1-105e-4d6c-a7a3-1ee679d19fd1
-- title:
--   Existence of a maximal drawable supergraph
-- statement:
--   Every finite drawable graph has a drawable supergraph on the same vertex type that is maximal among drawable supergraphs under graph inclusion.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.exists_maximal_planar_supergraph__p2m_754c9e67_063f_454f_af82_f5a72bd27cdb_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V) (hM : HasPlanarDrawingOn M) :
    ∃ K : SimpleGraph V, M ≤ K ∧ HasPlanarDrawingOn K ∧
      ∀ L : SimpleGraph V, K ≤ L → HasPlanarDrawingOn L → L ≤ K := by sorry
