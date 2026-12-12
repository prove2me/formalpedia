-- Prove2me | Theorems.hex_15.hex_8a.Thm_AlonTarsiOhbaExtremal_tripartite_hyperbola_equivalence
-- name    : AlonTarsiOhbaExtremal.tripartite_hyperbola_equivalence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:44:46.264312+00:00
-- url     : https://prove2.me/theorems/158a2bf3-b47c-5e9f-b011-87b8314e167b
-- title:
--   Tripartite hyperbola equivalence: Theorem 3a (Exact Central-Tight Hyperbola Equivalence):
-- statement:
--   Theorem 3a (Exact Central-Tight Hyperbola Equivalence):
--       For 3 | (ab + ac + bc) with D0 = (ab + ac + bc + 3)/3,
--       2 * D0 >= bc + 1 iff (b - 2a)(c - 2a) <= 4a^2 + 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.tripartite_hyperbola_equivalence` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L326-L344

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.tripartite_hyperbola_equivalence (a b c D0 : Int)
    (hD : 3 * D0 = a * b + a * c + b * c + 3) :
    (b * c + 1 ≤ 2 * D0) ↔ ((b - 2 * a) * (c - 2 * a) ≤ 4 * (a * a) + 3) := by sorry
