-- Prove2me | Theorems.hex_13.hex_c6.Thm_WilliamsonShmoys_planar_extension_step_closes
-- name    : WilliamsonShmoys.planar_extension_step_closes
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T05:25:31.417573+00:00
-- url     : https://prove2.me/theorems/13c66bb6-aa35-4853-8332-2e362927f3fd
-- title:
--   A finite planar edge-extension step yields a connected supergraph
-- statement:
--   If every disconnected planar supergraph of a finite planar graph admits a planar extension with an edge joining previously unreachable vertices, then the original graph has a connected planar supergraph on the same vertices.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.planar_extension_step_closes
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hStep : ∀ (K : SimpleGraph V), G ≤ K →
      WilliamsonShmoys.HasPlanarDrawingOn K → ¬ K.Connected →
      ∃ H : SimpleGraph V,
        K ≤ H ∧ WilliamsonShmoys.HasPlanarDrawingOn H ∧
        ∃ u v : V, ¬ K.Reachable u v ∧ H.Adj u v) :
    ∃ H : SimpleGraph V,
      G ≤ H ∧ WilliamsonShmoys.HasPlanarDrawingOn H ∧ H.Connected := by sorry
