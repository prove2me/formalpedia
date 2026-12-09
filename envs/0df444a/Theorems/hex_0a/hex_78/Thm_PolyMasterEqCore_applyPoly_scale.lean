-- Prove2me | Theorems.hex_0a.hex_78.Thm_PolyMasterEqCore_applyPoly_scale
-- name    : PolyMasterEqCore.applyPoly_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:00:44.862811+00:00
-- url     : https://prove2.me/theorems/0a78ec03-bb5c-595c-a90d-7d15581d061e
-- title:
--   Apply Poly scale (ARR-2026-52KPQAG60R9SRBQA)
-- statement:
--   Formalized theorem `PolyMasterEqCore.applyPoly_scale` from **Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems** (`ARR-2026-52KPQAG60R9SRBQA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PolyMasterEqCore.lean` (`ARR-2026-52KPQAG60R9SRBQA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems", AIRR.SCIENCE record ARR-2026-52KPQAG60R9SRBQA, https://airr.science/papers/ARR-2026-52KPQAG60R9SRBQA/ (DOI: 10.5281/zenodo.24645675) â€” lean/PolyMasterEqCore.lean#L42-L48

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA

open PolyMasterEqCore

theorem PolyMasterEqCore.applyPoly_scale (c : Int) (p : List Int) (E : Nat → Int) (t : Nat) :
    applyPoly (polyScale c p) E t = c * applyPoly p E t := by sorry
