-- Prove2me | Theorems.hex_10.hex_f2.Thm_OrientedProductFreeDichotomy_dic_inv_pf_four_sets_disjoint
-- name    : OrientedProductFreeDichotomy.dic_inv_pf_four_sets_disjoint
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:43:34.096914+00:00
-- url     : https://prove2.me/theorems/10f2e7f1-7d46-53a8-8da8-571cd6557ede
-- title:
--   Dic inv pf four sets disjoint: Theorem 9 (Generalized Dicyclic Four-Set Pairwise Disjointness Engine, Theorem 4.1(2)):
-- statement:
--   Theorem 9 (Generalized Dicyclic Four-Set Pairwise Disjointness Engine, Theorem 4.1(2)):
--       For ANY abstract abelian group A with involution z (z^2 = 1), ANY oriented product-free
--       subset S = U u Vx of Dic(A, z), and ANY v in V (i.e. S (v, true)), ALL SIX pairwise
--       intersections among the four subsets V, zV, vU, vU^{-1} of A are EMPTY!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OrientedProductFreeDichotomy.dic_inv_pf_four_sets_disjoint` from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L493-L561

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.dic_inv_pf_four_sets_disjoint {A : Type} (Aops : AbGroupOps A) (z : A)
    (hz2 : Aops.mul z z = Aops.one) (S : A × Bool → Prop)
    (hInvPF : IsInvPF (dicOps Aops z hz2) S) (v : A) (hv : S (v, true)) :
    let U := fun a : A => S (a, false)
    let V := fun a : A => S (a, true)
    (∀ a : A, V a → ¬ V (Aops.mul z a)) ∧
    (∀ u : A, U u → ¬ V (Aops.mul v u)) ∧
    (∀ u : A, U u → ¬ V (Aops.mul v (Aops.inv u))) ∧
    (∀ v' u : A, V v' → U u → Aops.mul z v' ≠ Aops.mul v u) ∧
    (∀ v' u : A, V v' → U u → Aops.mul z v' ≠ Aops.mul v (Aops.inv u)) ∧
    (∀ u1 u2 : A, U u1 → U u2 → Aops.mul v u1 ≠ Aops.mul v (Aops.inv u2)) := by sorry
