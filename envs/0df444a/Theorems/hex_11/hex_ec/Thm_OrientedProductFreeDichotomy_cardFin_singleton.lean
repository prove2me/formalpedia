-- Prove2me | Theorems.hex_11.hex_ec.Thm_OrientedProductFreeDichotomy_cardFin_singleton
-- name    : OrientedProductFreeDichotomy.cardFin_singleton
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:50:27.496154+00:00
-- url     : https://prove2.me/theorems/11ec38ee-cf13-5540-ac7f-93d4f5819ef1
-- title:
--   Card Fin singleton (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFin_singleton` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L988-L1002

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFin_singleton {n : Nat} (a : Fin n) :
    cardFin (fun x : Fin n => decide (x = a)) = 1 := by sorry
