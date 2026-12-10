-- Prove2me | Theorems.hex_2d.hex_e3.Thm_CardinCollinsNagatsu2026_shortest_words
-- name    : CardinCollinsNagatsu2026.shortest_words
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:28:35.815615+00:00
-- url     : https://prove2.me/theorems/2de30e28-9613-511b-a3a0-48426022b123
-- title:
--   Shortest block-crossing words
-- statement:
--   If s != 1 or b_0 > 0, no block-crossing word is shorter than ceil(s/2), and the number of block-crossing words of length ceil(s/2) is L_s(b_0; b_1,...,b_s).
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 4, Proposition (label prop:shortest-words), eqs. eq:Leven and eq:Lodd

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem shortest_words (b0 : ℕ) {s Q : ℕ} (b : Fin s → ℕ) (hb : ∀ t, 1 ≤ b t)
    (lab : Fin Q → Option (Fin s))
    (h0 : (univ.filter (fun x => lab x = none)).card = b0)
    (hbt : ∀ t, (univ.filter (fun x => lab x = some t)).card = b t) (hs : s ≠ 1 ∨ 0 < b0) :
    (∀ g < (s + 1) / 2, (crossingWords Q g s lab).card = 0) ∧
      (crossingWords Q ((s + 1) / 2) s lab).card = Lcount b0 b := by sorry

end CardinCollinsNagatsu2026
