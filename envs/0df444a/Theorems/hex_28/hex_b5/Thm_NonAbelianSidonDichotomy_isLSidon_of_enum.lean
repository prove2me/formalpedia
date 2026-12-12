-- Prove2me | Theorems.hex_28.hex_b5.Thm_NonAbelianSidonDichotomy_isLSidon_of_enum
-- name    : NonAbelianSidonDichotomy.isLSidon_of_enum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:44:15.700073+00:00
-- url     : https://prove2.me/theorems/28b534b7-e01c-5cd9-9793-ac5fe6a3ca17
-- title:
--   Is LSidon of enum: Helper: verify IsLSidon on a finite enumerated witness list via fast Fin k decide
-- statement:
--   Helper: verify IsLSidon on a finite enumerated witness list via fast Fin k decide.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.isLSidon_of_enum` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L2475-L2484

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.isLSidon_of_enum {G : Type} [DecidableEq G] (Gops : GroupOps G)
    {k : Nat} (w : Fin k → G)
    (hcheck : ∀ i j r s : Fin k, i ≠ j → r ≠ s →
      Gops.mul (w i) (Gops.inv (w j)) = Gops.mul (w r) (Gops.inv (w s)) → w i = w r ∧ w j = w s) :
    IsLSidon Gops (fun g => ∃ i : Fin k, g = w i) := by sorry
