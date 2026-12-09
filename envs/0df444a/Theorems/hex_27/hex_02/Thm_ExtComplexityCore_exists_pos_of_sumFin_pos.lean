-- Prove2me | Theorems.hex_27.hex_02.Thm_ExtComplexityCore_exists_pos_of_sumFin_pos
-- name    : ExtComplexityCore.exists_pos_of_sumFin_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:38:17.198184+00:00
-- url     : https://prove2.me/theorems/270283b0-2115-50cf-8a21-35bd138cc3f1
-- title:
--   Exists pos of sum Fin pos: Helper: if a nonnegative sum over Fin r is strictly positive, some term is strictly positive
-- statement:
--   Helper: if a nonnegative sum over Fin r is strictly positive, some term is strictly positive.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtComplexityCore.exists_pos_of_sumFin_pos` from `lean/ExtComplexityCore.lean` (`ARR-2026-0WKHQBJJDA8C4VPT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rational and Constructive Lean 4 Certificates for Non-Additivity of Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-0WKHQBJJDA8C4VPT, https://airr.science/papers/ARR-2026-0WKHQBJJDA8C4VPT/ (DOI: 10.5281/zenodo.24651623) â€” lean/ExtComplexityCore.lean#L193-L205

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT

open ExtComplexityCore

theorem ExtComplexityCore.exists_pos_of_sumFin_pos {r : Nat} (f : Fin r → Int)
    (hnn : ∀ k, 0 ≤ f k) (hpos : 0 < sumFin f) : ∃ k : Fin r, 0 < f k := by sorry
