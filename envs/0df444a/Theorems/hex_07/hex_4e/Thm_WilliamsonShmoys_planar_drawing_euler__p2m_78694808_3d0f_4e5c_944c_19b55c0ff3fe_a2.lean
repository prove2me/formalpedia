-- Prove2me | Theorems.hex_07.hex_4e.Thm_WilliamsonShmoys_planar_drawing_euler__p2m_78694808_3d0f_4e5c_944c_19b55c0ff3fe_a2
-- name    : WilliamsonShmoys.planar_drawing_euler__p2m_78694808_3d0f_4e5c_944c_19b55c0ff3fe_a2
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-10-29T21:38:15.152935+00:00
-- url     : https://prove2.me/theorems/074e8e58-a3f4-4dd5-9d12-4a817bd86e3f
-- title:
--   Euler formula for faces of a planar drawing
-- statement:
--   For a finite graph with an injective vertex placement and edge arcs that meet only at common endpoints, the number of vertices plus the number of connected components of the drawing complement equals the number of edges plus one plus the number of graph components. The proof must also establish that the complement has finitely many connected components.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_5d.hex_1d.Def_WilliamsonShmoys_PlanarDrawingFaces__p2m_1080ccf9_69ad_46ce_852f_7faab6d5860a_a9
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_euler__p2m_78694808_3d0f_4e5c_944c_19b55c0ff3fe_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (p : V → ℝ × ℝ) (arc : V → V → ℝ → ℝ × ℝ)
    (hp : Function.Injective p)
    (ha : ∀ u v, u < v → G.Adj u v →
      ContinuousOn (arc u v) (Set.Icc 0 1) ∧
      Set.InjOn (arc u v) (Set.Icc 0 1) ∧
      arc u v 0 = p u ∧ arc u v 1 = p v ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, arc u v t ≠ p w)
    (hi : ∀ u v x y, u < v → x < y → G.Adj u v → G.Adj x y →
      (u, v) ≠ (x, y) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ s ∈ Set.Icc (0 : ℝ) 1, arc u v t = arc x y s →
          (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1)) :
    Nat.card V + Nat.card (WilliamsonShmoys_PlanarDrawingFaces__p2m_1080ccf9_69ad_46ce_852f_7faab6d5860a_a9 G p arc) =
      G.edgeSet.ncard + 1 + Nat.card G.ConnectedComponent := by sorry
