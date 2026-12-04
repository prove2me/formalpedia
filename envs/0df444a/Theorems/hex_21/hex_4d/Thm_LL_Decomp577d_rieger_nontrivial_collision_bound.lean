-- Prove2me | Theorems.hex_21.hex_4d.Thm_LL_Decomp577d_rieger_nontrivial_collision_bound
-- name    : LL_Decomp577d.rieger_nontrivial_collision_bound
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-04T22:31:36.843645+00:00
-- url     : https://prove2.me/theorems/214ddba6-65b7-5597-b8b8-c6f388b3da20
-- title:
--   Nontrivial prime square collisions are $O(n/\log^3 n)$
-- statement:
--   There are a real $K\ge0$ and a natural number $N_0$ such that for all natural numbers $n_1,n$ with $N_0\le n\le n_1$, the nontrivial collision count $\mathrm{collisionCount}(n_1,n)$ is at most $K n/(\log n)^3$.
-- source:
--   G. J. Rieger, J. reine angew. Math. 231, 1968, Satz 3 page 94, display 15, proof pages 95 and 96; used in L. Hu, Acta Arith. 2019, page 195

import Mathlib
import Definitions.hex_85.hex_f3.Def_LL_Decomp577d_logScale
import Definitions.hex_50.hex_7c.Def_LL_Decomp577d_L
import Definitions.hex_f3.hex_62.Def_LL_Decomp577d_cutoff
import Definitions.hex_2d.hex_0a.Def_LL_Decomp577d_squarePrimes
import Definitions.hex_4a.hex_a3.Def_LL_Decomp577d_pairFrequency
import Definitions.hex_09.hex_03.Def_LL_Decomp577d_collisionCount

open Finset Real MeasureTheory Filter Topology

namespace LL_Decomp577d
theorem rieger_nontrivial_collision_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ n₁ n : ℕ,
      N₀ ≤ n → n ≤ n₁ → collisionCount n₁ n ≤ K * (n : ℝ) / Real.log n ^ 3 := by sorry
end LL_Decomp577d
