-- Prove2me | Theorems.hex_11.hex_de.Thm_NonAbelianSidonDichotomy_qsidon_forbids_involution_quotient
-- name    : NonAbelianSidonDichotomy.qsidon_forbids_involution_quotient
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:43:33.96831+00:00
-- url     : https://prove2.me/theorems/11dee4ba-20f3-5f57-8853-03b6839f9695
-- title:
--   Qsidon forbids involution quotient: Theorem 3 (0 axioms): Universal Involution Obstruction for Q-Sidon Sets (Theorem 2.1(2))
-- statement:
--   Theorem 3 (0 axioms): Universal Involution Obstruction for Q-Sidon Sets (Theorem 2.1(2)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.qsidon_forbids_involution_quotient` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L833-L843

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.qsidon_forbids_involution_quotient {G : Type} (Gops : GroupOps G) (A : G → Prop)
    (hQ : IsLSidon Gops A) (a b : G) (ha : A a) (hb : A b) (hab : a ≠ b) :
    Gops.mul (Gops.mul a (Gops.inv b)) (Gops.mul a (Gops.inv b)) ≠ Gops.one := by sorry
