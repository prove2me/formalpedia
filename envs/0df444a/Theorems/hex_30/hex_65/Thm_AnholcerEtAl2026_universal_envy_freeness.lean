-- Prove2me | Theorems.hex_30.hex_65.Thm_AnholcerEtAl2026_universal_envy_freeness
-- name    : AnholcerEtAl2026.universal_envy_freeness
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:27:50.65378+00:00
-- url     : https://prove2.me/theorems/30652bb8-2167-5ab1-975a-e864eda02227
-- title:
--   Theorem 4.6: universal envy-freeness
-- statement:
--   For $m>0$: if $G$ has no isolated vertex, a word of length $m$ that is envy-free along $G$ for every Borda profile exists iff $G$ has a $K_2$ component and $m\equiv0,3\pmod4$; if $G$ is connected and $n\ge3$, no such word exists.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Theorem 4.6

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem universal_envy_freeness {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (hm : 0 < m) :
    ((∀ v, ∃ u, G.Adj v u) →
      ((∃ w : List (Fin n), w.length = m ∧ EnvyFreeUniversal G w) ↔
        HasK2Component G ∧ (m % 4 = 0 ∨ m % 4 = 3))) ∧
    (G.Connected → 3 ≤ n → ¬ ∃ w : List (Fin n), w.length = m ∧ EnvyFreeUniversal G w) := by sorry

end AnholcerEtAl2026
