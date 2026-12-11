-- Prove2me | Theorems.hex_28.hex_c5.Thm_OrientedProductFreeDichotomy_cardFin_swap
-- name    : OrientedProductFreeDichotomy.cardFin_swap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:46:11.136242+00:00
-- url     : https://prove2.me/theorems/28c5f4a0-a907-53a3-9bad-f0e25fc2dd51
-- title:
--   Card Fin swap (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFin_swap` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L737-L767

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFin_swap {n : Nat} (P : Fin n → Bool) (a b : Fin n) :
    cardFin (fun x => P (swapFin a b x)) = cardFin P := by sorry
