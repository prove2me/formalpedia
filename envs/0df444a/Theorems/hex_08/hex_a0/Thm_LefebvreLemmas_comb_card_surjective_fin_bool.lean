-- Prove2me | Theorems.hex_08.hex_a0.Thm_LefebvreLemmas_comb_card_surjective_fin_bool
-- name    : LefebvreLemmas.comb_card_surjective_fin_bool
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:25.134658+00:00
-- url     : https://prove2.me/theorems/08a058ad-33db-549e-9ee6-1927f8dfb4a0
-- title:
--   Surjections onto bool
-- statement:
--   For every $n \ge 1$, the number of surjections from an $n$-element set onto a $2$-element set is $2^{n}-2$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_card_surjective_fin_bool (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun f : Fin n → Bool => Function.Surjective f)).card = 2 ^ n - 2 := by sorry
end LefebvreLemmas
