-- Prove2me | Theorems.hex_12.hex_dc.Thm_NonAbelianSidonDichotomy_allFin_iff
-- name    : NonAbelianSidonDichotomy.allFin_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:44:36.819604+00:00
-- url     : https://prove2.me/theorems/12dc1391-dc43-517d-8f3a-3304d742dc9a
-- title:
--   All Fin iff (ARR-2026-6FBAMYYPW39E3VW3)
-- statement:
--   Formalized theorem `NonAbelianSidonDichotomy.allFin_iff` from **Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Product-Sidon-Trivial Groups** (`ARR-2026-6FBAMYYPW39E3VW3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L220-L226

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.allFin_iff {n : Nat} (P : Fin n → Bool) :
    allFin P = true ↔ ∀ x : Fin n, P x = true := by sorry
