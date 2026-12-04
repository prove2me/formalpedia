-- Prove2me | Theorems.hex_14.hex_04.Thm_LefebvreLemmas_comb_ramsey_three_three_of_six_le
-- name    : LefebvreLemmas.comb_ramsey_three_three_of_six_le
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:04.057502+00:00
-- url     : https://prove2.me/theorems/1404c923-df0d-5b0e-a174-c2830b8033d5
-- title:
--   Ramsey three three upper
-- statement:
--   For $n \ge 6$, every simple graph $G$ on $n$ vertices satisfies: $G$ or its complement $\overline G$ contains a triangle. Hence $R(3,3)\le 6$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore
--   Classical: R(3,3) = 6, Greenwood and Gleason, Combinatorial relations and chromatic graphs, Canad. J. Math. 7 (1955).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_ramsey_three_three_of_six_le (n : ℕ) (hn : 6 ≤ n) (G : SimpleGraph (Fin n)) :
    ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 3 := by sorry
end LefebvreLemmas
