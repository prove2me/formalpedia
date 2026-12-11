-- Prove2me | Theorems.hex_19.hex_de.Thm_OrientedProductFreeDichotomy_cardFinAux_update_lt
-- name    : OrientedProductFreeDichotomy.cardFinAux_update_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:45:32.373864+00:00
-- url     : https://prove2.me/theorems/19de6086-0e7e-5a94-b3d5-da49f31111cb
-- title:
--   Card Fin Aux update lt (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFinAux_update_lt` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L690-L712

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFinAux_update_lt {n : Nat} (P : Fin n → Bool) (i : Fin n) (v : Bool) :
    ∀ (k : Nat) (hk : k ≤ n), i.val < k →
      cardFinAux (updateFin P i v) k hk + boolToNat (P i) =
        cardFinAux P k hk + boolToNat v := by sorry
