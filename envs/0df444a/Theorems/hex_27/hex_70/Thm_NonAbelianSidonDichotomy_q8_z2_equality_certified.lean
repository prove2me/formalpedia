-- Prove2me | Theorems.hex_27.hex_70.Thm_NonAbelianSidonDichotomy_q8_z2_equality_certified
-- name    : NonAbelianSidonDichotomy.q8_z2_equality_certified
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:45:44.185841+00:00
-- url     : https://prove2.me/theorems/27705bff-e251-5f20-bd80-5c3d80aad9e9
-- title:
--   Q8 z2 equality certified: Theorem 23: In-Kernel Certification of Q_8 x Z_2 Equality Witness (Theorem 2.1(2) & 5.1(2)):
-- statement:
--   Theorem 23: In-Kernel Certification of Q_8 x Z_2 Equality Witness (Theorem 2.1(2) & 5.1(2)):
--       {(1,0), (i,0), (j,0), (k,1)} is Q-Sidon of size 4 attaining 4*3 + 1 = 13 = 16 - 3,
--       with |Sq(Q_8 x Z_2)| = 2 and sigma_SP(Q_8 x Z_2) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.q8_z2_equality_certified` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L2492-L2504

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.q8_z2_equality_certified :
    let G := prodOps q8Ops z2BoolOps.toGroupOps
    IsLSidon G (fun p => ∃ i : Fin 4, p = q8z2Wit i) ∧
    (∀ i j : Fin 4, q8z2Wit i = q8z2Wit j → i = j) ∧
    (∀ x : Fin 8 × Bool, G.mul x x = (⟨0, by decide⟩, false) ∨ G.mul x x = (⟨1, by decide⟩, false)) ∧
    (∀ x y : Fin 8 × Bool, G.mul x y ≠ G.mul y x → G.mul x x = G.mul y y) := by sorry
