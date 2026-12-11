-- Prove2me | Theorems.hex_30.hex_aa.Thm_OrientedProductFreeDichotomy_cardFin_zero_of_false
-- name    : OrientedProductFreeDichotomy.cardFin_zero_of_false
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:45:02.932091+00:00
-- url     : https://prove2.me/theorems/30aa338f-907b-5f7c-bbc8-ddc792010d57
-- title:
--   Card Fin zero of false (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFin_zero_of_false` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L629-L631

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFin_zero_of_false {n : Nat} (P : Fin n → Bool)
    (h : ∀ x : Fin n, P x = false) : cardFin P = 0 := by sorry
