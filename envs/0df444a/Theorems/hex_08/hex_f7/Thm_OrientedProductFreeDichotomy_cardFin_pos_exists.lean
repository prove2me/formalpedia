-- Prove2me | Theorems.hex_08.hex_f7.Thm_OrientedProductFreeDichotomy_cardFin_pos_exists
-- name    : OrientedProductFreeDichotomy.cardFin_pos_exists
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:44:57.091926+00:00
-- url     : https://prove2.me/theorems/08f74e5b-0a92-5175-86b1-bee89f4c5488
-- title:
--   Card Fin pos exists (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFin_pos_exists` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L616-L618

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFin_pos_exists {n : Nat} (P : Fin n → Bool)
    (h : 0 < cardFin P) : ∃ x : Fin n, P x = true := by sorry
