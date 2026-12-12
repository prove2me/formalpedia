-- Prove2me | Theorems.hex_1c.hex_48.Thm_AlonTarsiOhbaExtremal_range_succ_foldl
-- name    : AlonTarsiOhbaExtremal.range_succ_foldl
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:45:09.837812+00:00
-- url     : https://prove2.me/theorems/1c48a1cd-7dd9-5bfe-8905-de4b8ddd75f4
-- title:
--   Range succ foldl (ARR-2026-041XT6CP8F9NR86C)
-- statement:
--   Formalized theorem `AlonTarsiOhbaExtremal.range_succ_foldl` from **Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi-Ohba Closure for m_1 <= 6** (`ARR-2026-041XT6CP8F9NR86C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L392-L395

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.range_succ_foldl (n : Nat) (f : Nat → Int) :
    (List.range (n + 1)).foldl (fun acc x => acc + f x) 0
      = (List.range n).foldl (fun acc x => acc + f x) 0 + f n := by sorry
