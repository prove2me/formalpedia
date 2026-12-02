-- Prove2me | Theorems.hex_17.hex_7c.Thm_AnholcerEtAl2026_exact_defect
-- name    : AnholcerEtAl2026.exact_defect
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:33:22.08459+00:00
-- url     : https://prove2.me/theorems/177ceb69-180a-5ac8-9e33-d25658040362
-- title:
--   Theorem 2.7: exact defect
-- statement:
--   For $i\ne j$, $X_j$ nonempty and every $h$: $\delta^h_{ij}(w)=F_j-F_i-c(D^h_j)+\Lambda^h_{ij}$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Theorem 2.7, formula (2.1)

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem exact_defect {n : ℕ} (w : List (Fin n)) (i j : Fin n) (hij : i ≠ j)
    (hX : (turnsOf w j).Nonempty) (h : ℕ) :
    maxDefect w h i j =
      (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) + Lam w h i j := by sorry

end AnholcerEtAl2026
