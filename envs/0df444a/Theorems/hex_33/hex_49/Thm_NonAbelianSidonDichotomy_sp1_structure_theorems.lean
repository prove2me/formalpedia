-- Prove2me | Theorems.hex_33.hex_49.Thm_NonAbelianSidonDichotomy_sp1_structure_theorems
-- name    : NonAbelianSidonDichotomy.sp1_structure_theorems
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:45:26.598872+00:00
-- url     : https://prove2.me/theorems/3349a708-b84b-5d2d-ba6c-b315037ad220
-- title:
--   Sp1 structure theorems: Theorem 19: Steps (a)-(c) of Theorem 5.1(2) with PROVED centrality of c, c^2 = 1, and c != 1
-- statement:
--   Theorem 19: Steps (a)-(c) of Theorem 5.1(2) with PROVED centrality of c, c^2 = 1, and c != 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.sp1_structure_theorems` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L1830-L1950

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.sp1_structure_theorems {G : Type} [DecidableEq G] (Gops : GroupOps G)
    (hsp : ∀ x y : G, Gops.mul x y ≠ Gops.mul y x → Gops.mul x x = Gops.mul y y) :
    (∀ x y w u : G, Gops.mul x w ≠ Gops.mul w x → Gops.mul y u ≠ Gops.mul u y →
      Gops.mul x x = Gops.mul y y) ∧
    (∀ x w z : G, Gops.mul x w ≠ Gops.mul w x → IsCentral Gops z →
      Gops.mul z z = Gops.one) ∧
    (∀ x y : G, Gops.mul x y ≠ Gops.mul y x →
      IsCentral Gops (Gops.mul x x) ∧
      Gops.mul (Gops.mul x x) (Gops.mul x x) = Gops.one ∧
      Gops.mul x x ≠ Gops.one ∧
      Gops.mul y x = Gops.mul (Gops.mul x y) (Gops.mul x x)) := by sorry
