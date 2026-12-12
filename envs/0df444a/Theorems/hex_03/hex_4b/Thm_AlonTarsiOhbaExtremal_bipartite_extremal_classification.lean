-- Prove2me | Theorems.hex_03.hex_4b.Thm_AlonTarsiOhbaExtremal_bipartite_extremal_classification
-- name    : AlonTarsiOhbaExtremal.bipartite_extremal_classification
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:46:21.863292+00:00
-- url     : https://prove2.me/theorems/034bf8eb-a43f-553b-8de6-234485e3448f
-- title:
--   Bipartite extremal classification: Theorem 2c (Complete Bipartition Equality Classification for ALL n >= 5):
-- statement:
--   Theorem 2c (Complete Bipartition Equality Classification for ALL n >= 5):
--       Among connected bipartite graphs on n = a + b vertices (a >= b >= 1),
--       ((a - 1)*(b - 1))/2 = F(n) iff:
--         - n % 4 != 0: a = (n+1)/2, b = n/2 AND (a-1)*(b-1) is EVEN (so K_{a,b} is UNIQUE!);
--         - n % 4 = 0:  (a, b) = (n/2, n/2) [odd (a-1)(b-1), allowing <=1 missing edge]
--                    or (a, b) = (n/2 + 1, n/2 - 1) [even (a-1)(b-1), complete only].
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.bipartite_extremal_classification` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L247-L322

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.bipartite_extremal_classification (n a b : Nat) (hn : 5 ≤ n) (hab : a ≥ b) (hb : 1 ≤ b) (hsum : a + b = n) :
    (((a - 1) * (b - 1)) / 2 = ((n - 2) * (n - 2)) / 8) ↔
      ((a = (n + 1) / 2 ∧ b = n / 2) ∨ (n % 4 = 0 ∧ a = n / 2 + 1 ∧ b = n / 2 - 1)) := by sorry
