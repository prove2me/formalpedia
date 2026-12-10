-- Prove2me | Theorems.hex_48.hex_38.Thm_OrientedProductFreeDichotomy_cardFinAux_congr
-- name    : OrientedProductFreeDichotomy.cardFinAux_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:43:45.370897+00:00
-- url     : https://prove2.me/theorems/48389a7d-881a-5fff-a3a0-7ec219f17d01
-- title:
--   Card Fin Aux congr (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFinAux_congr` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L581-L587

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFinAux_congr {n : Nat} (P Q : Fin n → Bool)
    (h : ∀ x : Fin n, P x = Q x) :
    ∀ (k : Nat) (hk : k ≤ n), cardFinAux P k hk = cardFinAux Q k hk := by sorry
