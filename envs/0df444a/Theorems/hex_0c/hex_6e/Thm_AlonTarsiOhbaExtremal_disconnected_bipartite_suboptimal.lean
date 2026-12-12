-- Prove2me | Theorems.hex_0c.hex_6e.Thm_AlonTarsiOhbaExtremal_disconnected_bipartite_suboptimal
-- name    : AlonTarsiOhbaExtremal.disconnected_bipartite_suboptimal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:46:15.75696+00:00
-- url     : https://prove2.me/theorems/0c6e7426-39d5-506a-8a37-3eda68b82d1a
-- title:
--   Disconnected bipartite suboptimal: Theorem 2b (Disconnected Bipartite Suboptimality for ALL n >= 5):
-- statement:
--   Theorem 2b (Disconnected Bipartite Suboptimality for ALL n >= 5):
--       Splitting n vertices into two non-empty parts n1 + n2 = n strictly drops the extremal ceiling.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.disconnected_bipartite_suboptimal` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L233-L245

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.disconnected_bipartite_suboptimal (n n1 n2 : Nat) (hn : 5 ≤ n)
    (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (hsum : n1 + n2 = n) :
    ((n1 - 2) * (n1 - 2)) / 8 + ((n2 - 2) * (n2 - 2)) / 8 < ((n - 2) * (n - 2)) / 8 := by sorry
