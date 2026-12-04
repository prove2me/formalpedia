-- Prove2me | Theorems.hex_04.hex_26.Thm_LefebvreLemmas_comb_card_powersetCard_filter_mem
-- name    : LefebvreLemmas.comb_card_powersetCard_filter_mem
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:02.923094+00:00
-- url     : https://prove2.me/theorems/04261bed-6913-5032-bfca-a5444a35d5ce
-- title:
--   Card subsets containing
-- statement:
--   Let $X$ be a set with $n+1$ elements and $x \in X$. The number of $(k+1)$-element subsets of $X$ containing $x$ equals $\binom{n}{k}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_card_powersetCard_filter_mem (n k : ℕ) (x : Fin (n + 1)) :
    ((Finset.univ.powersetCard (k + 1)).filter (fun s : Finset (Fin (n + 1)) => x ∈ s)).card
      = n.choose k := by sorry
end LefebvreLemmas
