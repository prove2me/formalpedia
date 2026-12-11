-- Prove2me | Theorems.hex_48.hex_af.Thm_OrientedProductFreeDichotomy_cardFinAux_pos_exists
-- name    : OrientedProductFreeDichotomy.cardFinAux_pos_exists
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:43:59.361114+00:00
-- url     : https://prove2.me/theorems/48afe1af-57e5-58da-b177-1a27620fc8dc
-- title:
--   Card Fin Aux pos exists (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFinAux_pos_exists` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L606-L614

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFinAux_pos_exists {n : Nat} (P : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), 0 < cardFinAux P k hk → ∃ x : Fin n, P x = true := by sorry
