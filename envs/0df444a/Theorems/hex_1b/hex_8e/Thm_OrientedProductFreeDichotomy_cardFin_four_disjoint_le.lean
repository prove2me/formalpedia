-- Prove2me | Theorems.hex_1b.hex_8e.Thm_OrientedProductFreeDichotomy_cardFin_four_disjoint_le
-- name    : OrientedProductFreeDichotomy.cardFin_four_disjoint_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:45:43.957945+00:00
-- url     : https://prove2.me/theorems/1b8e6f26-a3ea-53c5-95ae-5aa796b79b23
-- title:
--   Card Fin four disjoint le: Theorem 13 (Four Pairwise-Disjoint Subsets Sum Bound, 0 axioms)
-- statement:
--   Theorem 13 (Four Pairwise-Disjoint Subsets Sum Bound, 0 axioms).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OrientedProductFreeDichotomy.cardFin_four_disjoint_le` from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L916-L943

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFin_four_disjoint_le {n : Nat} (A B C D : Fin n → Bool)
    (hAB : ∀ x : Fin n, A x = true → B x = false)
    (hAC : ∀ x : Fin n, A x = true → C x = false)
    (hAD : ∀ x : Fin n, A x = true → D x = false)
    (hBC : ∀ x : Fin n, B x = true → C x = false)
    (hBD : ∀ x : Fin n, B x = true → D x = false)
    (hCD : ∀ x : Fin n, C x = true → D x = false) :
    cardFin A + cardFin B + cardFin C + cardFin D ≤ n := by sorry
