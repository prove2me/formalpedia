-- Prove2me | Theorems.hex_3f.hex_95.Thm_AnholcerEtAl2026_complete_graph_spectrum
-- name    : AnholcerEtAl2026.complete_graph_spectrum
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:33:58.600211+00:00
-- url     : https://prove2.me/theorems/3f954727-31b2-52a3-8949-210462699f1c
-- title:
--   Theorem 6.7: complete graphs
-- statement:
--   $\sigma(K_n)=\mathbb N$ for $1\le n\le2$; $\sigma(K_3)=\{0,\dots,11\}$; $\sigma(K_4)=\{0,\dots,5\}\cup\{7,8,9\}$; $\sigma(K_n)=\{0,\dots,n+1\}\cup\{2n-1,2n\}$ for $n\ge5$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Theorem 6.7

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem complete_graph_spectrum (n : ℕ) :
    (1 ≤ n → n ≤ 2 → spectrum (⊤ : SimpleGraph (Fin n)) = Set.univ) ∧
    (n = 3 → spectrum (⊤ : SimpleGraph (Fin n)) = Set.Iic 11) ∧
    (n = 4 → spectrum (⊤ : SimpleGraph (Fin n)) = Set.Iic 5 ∪ {7, 8, 9}) ∧
    (5 ≤ n → spectrum (⊤ : SimpleGraph (Fin n)) = Set.Iic (n + 1) ∪ {2 * n - 1, 2 * n}) := by sorry

end AnholcerEtAl2026
