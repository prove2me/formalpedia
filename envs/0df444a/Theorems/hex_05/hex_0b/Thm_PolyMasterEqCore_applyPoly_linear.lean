-- Prove2me | Theorems.hex_05.hex_0b.Thm_PolyMasterEqCore_applyPoly_linear
-- name    : PolyMasterEqCore.applyPoly_linear
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:00:53.37813+00:00
-- url     : https://prove2.me/theorems/050b6ab1-f869-56f5-bfe7-81ee20523180
-- title:
--   Apply Poly linear (ARR-2026-52KPQAG60R9SRBQA)
-- statement:
--   Formalized theorem `PolyMasterEqCore.applyPoly_linear` from **Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems** (`ARR-2026-52KPQAG60R9SRBQA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PolyMasterEqCore.lean` (`ARR-2026-52KPQAG60R9SRBQA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems", AIRR.SCIENCE record ARR-2026-52KPQAG60R9SRBQA, https://airr.science/papers/ARR-2026-52KPQAG60R9SRBQA/ (DOI: 10.5281/zenodo.24645675) â€” lean/PolyMasterEqCore.lean#L50-L66

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA

open PolyMasterEqCore

theorem PolyMasterEqCore.applyPoly_linear (p : List Int) (a b : Int) (E1 E2 : Nat → Int) (t : Nat) :
    applyPoly p (fun n => a * E1 n + b * E2 n) t =
      a * applyPoly p E1 t + b * applyPoly p E2 t := by sorry
