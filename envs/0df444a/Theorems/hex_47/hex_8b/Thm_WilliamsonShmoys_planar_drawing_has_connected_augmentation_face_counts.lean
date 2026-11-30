-- Prove2me | Theorems.hex_47.hex_8b.Thm_WilliamsonShmoys_planar_drawing_has_connected_augmentation_face_counts
-- name    : WilliamsonShmoys.planar_drawing_has_connected_augmentation_face_counts
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-10-27T10:26:50.892984+00:00
-- url     : https://prove2.me/theorems/478b480d-4faa-46a1-b4b3-285a206f2b45
-- title:
--   Connected planar augmentation and face counts
-- statement:
--   A graph with the specified crossing-free drawing and at least three vertices has edge and face counts for a connected planar augmentation satisfying Euler’s relation and the minimum face-length bound.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_has_connected_augmentation_face_counts
    {V : Type} [Fintype V] [LinearOrder V]
    (T : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hT : WilliamsonShmoys.HasPlanarDrawingOn T) :
    ∃ m f : ℕ,
      T.edgeSet.ncard ≤ m ∧
      f + Fintype.card V = m + 2 ∧
      3 * f ≤ 2 * m := by sorry
