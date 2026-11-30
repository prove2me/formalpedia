-- Prove2me | Theorems.hex_05.hex_c1.Thm_KannanLattice_Pack_card_le_of_separated
-- name    : KannanLattice.Pack.card_le_of_separated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:47:34.796676+00:00
-- url     : https://prove2.me/theorems/05c18401-61f1-5f60-8afa-0af341925c87
-- title:
--   Packing bound for separated points in a ball
-- statement:
--   Let $F$ be a real normed space of finite dimension $d$, let $c\in F$, $R\ge 0$ and $\delta>0$. If $S\subseteq F$ is a finite set with $\|x-c\|\le R$ for all $x\in S$ and $\|x-y\|\ge\delta$ for all distinct $x,y\in S$, then
--
--   $$|S|\le\left(\frac{2R+\delta}{\delta}\right)^{d}.$$
--
--   The open balls of radius $\delta/2$ around the points of $S$ are pairwise disjoint and lie in the ball of radius $R+\delta/2$ around $c$, so comparing Haar measures gives the bound. In Kannan's Theorem (5.5) it bounds the number of points of a projected lattice, whose nonzero vectors have length at least $\delta$, inside the projection of a ball.
-- source:
--   Standard volume (packing) argument; used for the counting step of R. Kannan, Minkowski's Convex Body Theorem and Integer Programming, Math. Oper. Res. 12(3) 1987, p. 28 (proof of Theorem 5.5), https://doi.org/10.1287/moor.12.3.415

import Mathlib

namespace KannanLattice.Pack

/-- Packing bound: in a `d`-dimensional real normed space, a finite set of points lying in a
closed ball of radius `R` and pairwise at distance at least `δ > 0` has at most
`((2R + δ)/δ)^d` elements. -/
theorem card_le_of_separated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (S : Finset F) (c : F) (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hS : ∀ x ∈ S, ‖x - c‖ ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ ‖x - y‖) :
    (S.card : ℝ) ≤ ((2 * R + δ) / δ) ^ (Module.finrank ℝ F) := by sorry

end KannanLattice.Pack
