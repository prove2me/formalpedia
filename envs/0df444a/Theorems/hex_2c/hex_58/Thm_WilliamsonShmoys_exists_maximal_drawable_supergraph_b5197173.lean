-- Prove2me | Theorems.hex_2c.hex_58.Thm_WilliamsonShmoys_exists_maximal_drawable_supergraph_b5197173
-- name    : WilliamsonShmoys.exists_maximal_drawable_supergraph_b5197173
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T10:47:44.401667+00:00
-- url     : https://prove2.me/theorems/2c586013-a329-4ae2-87fe-b91302ff3ca7
-- title:
--   Finite maximal drawable supergraph
-- statement:
--   A drawable graph on a finite vertex type has a drawable supergraph with no proper drawable supergraph.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.exists_maximal_drawable_supergraph_b5197173
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V) (hM : WilliamsonShmoys.HasPlanarDrawingOn M) :
    Exists (fun N : SimpleGraph V =>
      And (M <= N)
        (And (WilliamsonShmoys.HasPlanarDrawingOn N)
          (∀ P : SimpleGraph V, N <= P →
            WilliamsonShmoys.HasPlanarDrawingOn P → P = N))) := by sorry
