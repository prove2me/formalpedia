-- Prove2me | Theorems.hex_11.hex_14.Thm_CardinCollinsNagatsu2026_shortest_words_none
-- name    : CardinCollinsNagatsu2026.shortest_words_none
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:28:47.995303+00:00
-- url     : https://prove2.me/theorems/1114f257-1f7e-5554-aced-2fa7b77bf560
-- title:
--   No crossing words when s = 1 and b_0 = 0
-- statement:
--   With one centered block and an empty base block, there are no block-crossing words of any length.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 4, Proposition (label prop:shortest-words)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem shortest_words_none {Q : ℕ} (lab : Fin Q → Option (Fin 1))
    (h0 : ∀ x, lab x ≠ none) (g : ℕ) :
    (crossingWords Q g 1 lab).card = 0 := by sorry

end CardinCollinsNagatsu2026
