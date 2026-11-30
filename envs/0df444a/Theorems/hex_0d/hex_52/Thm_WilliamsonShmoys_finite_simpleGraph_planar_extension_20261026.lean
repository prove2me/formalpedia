-- Prove2me | Theorems.hex_0d.hex_52.Thm_WilliamsonShmoys_finite_simpleGraph_planar_extension_20261026
-- name    : WilliamsonShmoys.finite_simpleGraph_planar_extension_20261026
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T01:56:56.824553+00:00
-- url     : https://prove2.me/theorems/0d52b472-f5e7-4d6d-b09b-e4c046374270
-- title:
--   Finiteness of simple graphs on a finite vertex type
-- statement:
--   There are finitely many simple graphs on any finite vertex type. This provides the finite ambient partial order needed by the parent argument.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib

theorem WilliamsonShmoys.finite_simpleGraph_planar_extension_20261026 {V : Type} [Fintype V] : Finite (SimpleGraph V) := by sorry
