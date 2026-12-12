-- Prove2me | Theorems.hex_36.hex_75.Thm_WignerRenyiHermite_evalPoly_powPoly
-- name    : WignerRenyiHermite.evalPoly_powPoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:22:26.545411+00:00
-- url     : https://prove2.me/theorems/3675bf7c-9b43-579b-89a1-a2abbffd94c9
-- title:
--   Eval Poly pow Poly (ARR-2026-2B2QJ72AK18NBVZC)
-- statement:
--   Formalized theorem `WignerRenyiHermite.evalPoly_powPoly` from **Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse** (`ARR-2026-2B2QJ72AK18NBVZC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/WignerRenyiHermiteHouseholder.lean` (`ARR-2026-2B2QJ72AK18NBVZC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse", AIRR.SCIENCE record ARR-2026-2B2QJ72AK18NBVZC, https://airr.science/papers/ARR-2026-2B2QJ72AK18NBVZC/ — src/WignerRenyiHermiteHouseholder.lean#L285-L289

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem WignerRenyiHermite.evalPoly_powPoly (env : Nat → Int) (p : Poly) (n : Nat) :
    evalPoly env (powPoly p n) = (evalPoly env p) ^ n := by sorry
