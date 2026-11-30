-- Prove2me | Theorems.hex_02.hex_8c.Thm_WilliamsonShmoys_exists_maximal_planar_supergraph__p2m_c6e7e4d2_ca9d_4ea4_bf6c_d30cb8b5a12f_a2
-- name    : WilliamsonShmoys.exists_maximal_planar_supergraph__p2m_c6e7e4d2_ca9d_4ea4_bf6c_d30cb8b5a12f_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T07:44:26.663144+00:00
-- url     : https://prove2.me/theorems/028c3839-39ea-4f46-a39d-0709e61e420f
-- title:
--   Existence of an inclusion-maximal drawable supergraph
-- statement:
--   Every drawable graph on the given finite vertex type has a drawable supergraph that is inclusion-maximal among drawable graphs on that same vertex type.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.exists_maximal_planar_supergraph__p2m_c6e7e4d2_ca9d_4ea4_bf6c_d30cb8b5a12f_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V) (hM : HasPlanarDrawingOn M)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ N : SimpleGraph V, M ≤ N ∧ HasPlanarDrawingOn N ∧
      ∀ K : SimpleGraph V, N ≤ K → HasPlanarDrawingOn K → K = N := by sorry
