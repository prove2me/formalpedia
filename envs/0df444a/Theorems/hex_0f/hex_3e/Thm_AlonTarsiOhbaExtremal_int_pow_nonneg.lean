-- Prove2me | Theorems.hex_0f.hex_3e.Thm_AlonTarsiOhbaExtremal_int_pow_nonneg
-- name    : AlonTarsiOhbaExtremal.int_pow_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:45:15.763298+00:00
-- url     : https://prove2.me/theorems/0f3e0462-2184-56c2-b62d-9f3372da124f
-- title:
--   Int pow nonneg (ARR-2026-041XT6CP8F9NR86C)
-- statement:
--   Formalized theorem `AlonTarsiOhbaExtremal.int_pow_nonneg` from **Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi-Ohba Closure for m_1 <= 6** (`ARR-2026-041XT6CP8F9NR86C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L526-L533

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.int_pow_nonneg (x : Int) (hx : 0 ≤ x) (k : Nat) : 0 ≤ x ^ k := by sorry
