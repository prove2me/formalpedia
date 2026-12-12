-- Prove2me | Theorems.hex_34.hex_b8.Thm_AlonTarsiOhbaExtremal_binom_eq_zero_of_lt
-- name    : AlonTarsiOhbaExtremal.binom_eq_zero_of_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:45:04.092994+00:00
-- url     : https://prove2.me/theorems/34b8484a-a4f1-5f4e-8af7-1458a8cc25af
-- title:
--   Binom eq zero of lt (ARR-2026-041XT6CP8F9NR86C)
-- statement:
--   Formalized theorem `AlonTarsiOhbaExtremal.binom_eq_zero_of_lt` from **Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi-Ohba Closure for m_1 <= 6** (`ARR-2026-041XT6CP8F9NR86C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L374-L385

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.binom_eq_zero_of_lt (n k : Nat) (h : n < k) : binom n k = 0 := by sorry
