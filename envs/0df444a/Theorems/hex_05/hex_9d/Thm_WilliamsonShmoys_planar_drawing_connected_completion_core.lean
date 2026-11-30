-- Prove2me | Theorems.hex_05.hex_9d.Thm_WilliamsonShmoys_planar_drawing_connected_completion_core
-- name    : WilliamsonShmoys.planar_drawing_connected_completion_core
-- status  : Disproved
-- author  : @Eyal1990
-- created : 2026-10-28T02:01:39.061425+00:00
-- url     : https://prove2.me/theorems/059d45ef-bcb0-41e5-8aba-fae535e0fe8a
-- title:
--   Connected completion of a finite planar drawing
-- statement:
--   Every finite graph with the supplied crossing-free drawing has a connected supergraph on the same vertex type that also has a crossing-free drawing.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_connected_completion_core
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn H) :
    ∃ K : SimpleGraph V,
      H ≤ K ∧ K.Connected ∧ WilliamsonShmoys.HasPlanarDrawingOn K := by
  sorry
