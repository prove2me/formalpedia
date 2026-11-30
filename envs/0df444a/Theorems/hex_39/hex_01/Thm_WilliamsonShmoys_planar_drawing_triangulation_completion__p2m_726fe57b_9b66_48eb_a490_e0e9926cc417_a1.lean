-- Prove2me | Theorems.hex_39.hex_01.Thm_WilliamsonShmoys_planar_drawing_triangulation_completion__p2m_726fe57b_9b66_48eb_a490_e0e9926cc417_a1
-- name    : WilliamsonShmoys.planar_drawing_triangulation_completion__p2m_726fe57b_9b66_48eb_a490_e0e9926cc417_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T05:19:34.356591+00:00
-- url     : https://prove2.me/theorems/39010df6-155f-482f-b0d9-cdc5767f59fc
-- title:
--   Fixed-vertex planar triangulation completion
-- statement:
--   Every drawable simple graph on a fixed finite vertex type with at least three vertices is a subgraph of a drawable graph on that same vertex type with exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_triangulation_completion__p2m_726fe57b_9b66_48eb_a490_e0e9926cc417_a1 {V : Type} [Fintype V] [LinearOrder V] (X : SimpleGraph V) (hX : WilliamsonShmoys.HasPlanarDrawingOn X) (hV : 3 ≤ Fintype.card V) : ∃ Y : SimpleGraph V, X ≤ Y ∧ WilliamsonShmoys.HasPlanarDrawingOn Y ∧ Y.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
