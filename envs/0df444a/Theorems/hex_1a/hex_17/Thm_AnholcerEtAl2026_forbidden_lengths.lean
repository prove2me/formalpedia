-- Prove2me | Theorems.hex_1a.hex_17.Thm_AnholcerEtAl2026_forbidden_lengths
-- name    : AnholcerEtAl2026.forbidden_lengths
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:28:04.14728+00:00
-- url     : https://prove2.me/theorems/1a17b2f1-45bb-5fec-a566-d634bf9348dd
-- title:
--   Theorem 6.3: forbidden lengths up to 3n
-- statement:
--   No word of length $m$ is universal for $K_n$ when $n\ge4$ and $n+2\le m\le2n-2$, or $n\ge4$ and $2n+2\le m\le3n-1$, or $n\ge5$ and $m\in\{2n+1,3n\}$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Theorem 6.3

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem forbidden_lengths (n m : ℕ) :
    ((4 ≤ n ∧ n + 2 ≤ m ∧ m ≤ 2 * n - 2) ∨ (4 ≤ n ∧ 2 * n + 2 ≤ m ∧ m ≤ 3 * n - 1) ∨
      (5 ≤ n ∧ (m = 2 * n + 1 ∨ m = 3 * n))) →
    m ∉ spectrum (⊤ : SimpleGraph (Fin n)) := by sorry

end AnholcerEtAl2026
