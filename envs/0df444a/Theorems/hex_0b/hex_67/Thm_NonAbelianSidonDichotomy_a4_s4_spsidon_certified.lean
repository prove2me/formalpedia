-- Prove2me | Theorems.hex_0b.hex_67.Thm_NonAbelianSidonDichotomy_a4_s4_spsidon_certified
-- name    : NonAbelianSidonDichotomy.a4_s4_spsidon_certified
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:44:27.534848+00:00
-- url     : https://prove2.me/theorems/0b675cbe-295a-5761-9edf-1f4e44aace4d
-- title:
--   A4 s4 spsidon certified: Theorem 25: In-Kernel Certification of SP-Sidon Witnesses in A_4 (size 3) and S_4 (size 4):
-- statement:
--   Theorem 25: In-Kernel Certification of SP-Sidon Witnesses in A_4 (size 3) and S_4 (size 4):
--       All elements are valid permutations (even for A_4), pairwise distinct, and all k^2 ordered
--       products are pairwise distinct (certifying sigma_SP(A_4) >= 3 and sigma_SP(S_4) >= 4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.a4_s4_spsidon_certified` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L2588-L2598

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.a4_s4_spsidon_certified :
    (∀ i : Fin 3, isPerm4 (a4Wit i) = true ∧ isEvenPerm4 (a4Wit i) = true) ∧
    (∀ i j k l : Fin 3, p4Eq (p4Comp (a4Wit i) (a4Wit j)) (p4Comp (a4Wit k) (a4Wit l)) = true →
      i = k ∧ j = l) ∧
    (∀ i : Fin 4, isPerm4 (s4Wit i) = true) ∧
    (∀ i j k l : Fin 4, p4Eq (p4Comp (s4Wit i) (s4Wit j)) (p4Comp (s4Wit k) (s4Wit l)) = true →
      i = k ∧ j = l) := by sorry
