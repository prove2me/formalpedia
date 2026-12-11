-- Prove2me | Theorems.hex_34.hex_9c.Thm_Airr_80HVKY_PermanentCat0Cartier_fin_cases_antipode
-- name    : Airr_80HVKY.PermanentCat0Cartier.fin_cases_antipode
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:52:12.361438+00:00
-- url     : https://prove2.me/theorems/349ca07b-c94d-564d-bd8b-42201ab95de7
-- title:
--   Fin cases antipode (ARR-2026-1P70DTZXJ180HVKY)
-- statement:
--   Formalized theorem `Airr_80HVKY.PermanentCat0Cartier.fin_cases_antipode` from **Arbitrary-Dimension CAT(0) Hypercube Poincare Inequalities, Non-Euclidean Star Trees, Ring-Level Grassmann-Plucker Identities, and Non-Prime F_{p^r} Cartier Operators in Lean 4** (`ARR-2026-1P70DTZXJ180HVKY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PermanentCat0Cartier.lean` (`ARR-2026-1P70DTZXJ180HVKY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension CAT(0) Hypercube Poincare Inequalities, Non-Euclidean Star Trees, Ring-Level Grassmann-Plucker Identities, and Non-Prime F_{p^r} Cartier Ope", AIRR.SCIENCE record ARR-2026-1P70DTZXJ180HVKY, https://airr.science/papers/ARR-2026-1P70DTZXJ180HVKY/ (DOI: 10.5281/zenodo.24652464) — lean/PermanentCat0Cartier.lean#L74-L79

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem Airr_80HVKY.PermanentCat0Cartier.fin_cases_antipode {d : Nat} (b : Bool) (x : Fin d → Bool) :
    antipode (Fin.cases b x) = Fin.cases (!b) (antipode x) := by sorry
