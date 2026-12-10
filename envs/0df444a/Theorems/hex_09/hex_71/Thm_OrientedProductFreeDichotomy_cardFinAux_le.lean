-- Prove2me | Theorems.hex_09.hex_71.Thm_OrientedProductFreeDichotomy_cardFinAux_le
-- name    : OrientedProductFreeDichotomy.cardFinAux_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:43:53.040352+00:00
-- url     : https://prove2.me/theorems/0971e948-fac5-5862-b492-5c10457a408e
-- title:
--   Card Fin Aux le (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFinAux_le` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L593-L601

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFinAux_le {n : Nat} (P : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), cardFinAux P k hk ≤ k := by sorry
