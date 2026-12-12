-- Prove2me | Theorems.hex_13.hex_15.Thm_NonAbelianSidonDichotomy_mul_right_cancel
-- name    : NonAbelianSidonDichotomy.mul_right_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:43:11.673475+00:00
-- url     : https://prove2.me/theorems/13154250-115a-51a2-9ddf-3f76b92d8e54
-- title:
--   Mul right cancel (ARR-2026-6FBAMYYPW39E3VW3)
-- statement:
--   Formalized theorem `NonAbelianSidonDichotomy.mul_right_cancel` from **Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Product-Sidon-Trivial Groups** (`ARR-2026-6FBAMYYPW39E3VW3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L74-L78

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.mul_right_cancel {G : Type} (Gops : GroupOps G) {a b c : G}
    (h : Gops.mul a c = Gops.mul b c) : a = b := by sorry
