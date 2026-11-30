-- Prove2me | Theorems.hex_23.hex_6f.Thm_WilliamsonShmoys_planar_drawing_has_maximal_completion__p2m_bcf9fc22_a10c_472d_8ae6_0fdb1da6c723_a1
-- name    : WilliamsonShmoys.planar_drawing_has_maximal_completion__p2m_bcf9fc22_a10c_472d_8ae6_0fdb1da6c723_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-31T22:00:39.177308+00:00
-- url     : https://prove2.me/theorems/236ff196-eb97-4260-bf50-22869620a85a
-- title:
--   Maximal drawable completion on the same vertices
-- statement:
--   Every drawable finite simple graph on at least three vertices is contained in a drawable graph on the same vertices that has no strictly larger drawable simple supergraph.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_has_maximal_completion__p2m_bcf9fc22_a10c_472d_8ae6_0fdb1da6c723_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ L : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn L ∧
      (∀ u v, K.Adj u v → L.Adj u v) ∧
      (∀ M : SimpleGraph V,
        WilliamsonShmoys.HasPlanarDrawingOn M →
        (∀ u v, L.Adj u v → M.Adj u v) →
        ∀ u v, M.Adj u v → L.Adj u v) := by sorry
