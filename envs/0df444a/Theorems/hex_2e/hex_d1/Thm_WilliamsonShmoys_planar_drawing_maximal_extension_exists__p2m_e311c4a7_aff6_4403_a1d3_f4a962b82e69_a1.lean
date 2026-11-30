-- Prove2me | Theorems.hex_2e.hex_d1.Thm_WilliamsonShmoys_planar_drawing_maximal_extension_exists__p2m_e311c4a7_aff6_4403_a1d3_f4a962b82e69_a1
-- name    : WilliamsonShmoys.planar_drawing_maximal_extension_exists__p2m_e311c4a7_aff6_4403_a1d3_f4a962b82e69_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T05:31:48.725391+00:00
-- url     : https://prove2.me/theorems/2ed1286a-7de6-468a-bf69-01a0ec2ad716
-- title:
--   Existence of an edge-maximal planar extension
-- statement:
--   Every finite graph with a drawing in the plane has a supergraph on the same vertices that still has such a drawing and is maximal among drawn planar supergraphs. The original edge set is contained in the extension's edge set.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.planar_drawing_maximal_extension_exists__p2m_e311c4a7_aff6_4403_a1d3_f4a962b82e69_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) :
    ∃ H : SimpleGraph V,
      G ≤ H ∧
      WilliamsonShmoys.HasPlanarDrawingOn H ∧
      G.edgeSet.ncard ≤ H.edgeSet.ncard ∧
      ∀ K : SimpleGraph V,
        H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K = H := by
  sorry
