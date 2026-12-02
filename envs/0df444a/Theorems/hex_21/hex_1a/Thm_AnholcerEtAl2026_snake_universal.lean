-- Prove2me | Theorems.hex_21.hex_1a.Thm_AnholcerEtAl2026_snake_universal
-- name    : AnholcerEtAl2026.snake_universal
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:27:00.391915+00:00
-- url     : https://prove2.me/theorems/211aaad7-d70a-59cb-a7e1-109f773d1d87
-- title:
--   Proposition 4.2: the snake
-- statement:
--   For $n\ge1$, the snake $1\,2\cdots n\,n\cdots2\,1$ and the word $n\,1\,2\cdots(n-1)\,(n-1)\cdots2\,1$ are universal for $K_n$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Proposition 4.2

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem snake_universal (n : ℕ) (hn : 1 ≤ n) :
    Universal ⊤ (snake n) ∧ Universal ⊤ (snake' n (by omega)) := by sorry

end AnholcerEtAl2026
