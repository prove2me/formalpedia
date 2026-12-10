-- Prove2me | Theorems.hex_3d.hex_cf.Thm_Lee2026_lemma31
-- name    : Lee2026.lemma31
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:34:05.336676+00:00
-- url     : https://prove2.me/theorems/3dcfea66-5b8a-57aa-9b9f-172bfa68d155
-- title:
--   Lemma 3.1 (projection inequality)
-- statement:
--   Let $K$ be a convex set in a real inner product space, $u\in K$, and $p$ a point of $K$ nearest to $w$. Then $\|p-u\|^2\le\|w-u\|^2-\|w-p\|^2$.
-- source:
--   J. Lee, Projection compensates for an overestimated Polyak target, arXiv:2612.04757v1 (2026), Lemma 3.1

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib

namespace Lee2026

open RealInnerProductSpace

theorem lemma31 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F} (hK : Convex ℝ K) {w u p : F}
    (hu : u ∈ K) (hp : IsNearest K w p) : ‖p - u‖ ^ 2 ≤ ‖w - u‖ ^ 2 - ‖w - p‖ ^ 2 := by sorry

end Lee2026
