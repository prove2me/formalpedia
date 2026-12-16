-- Prove2me | Theorems.hex_1f.hex_ba.Thm_P10AnfMinWeightTheorem
-- name    : P10AnfMinWeightTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T10:24:06.414097+00:00
-- url     : https://prove2.me/theorems/1fba2205-96f5-5f9b-a9d9-5cb1f5ad6f99
-- title:
--   Minimum nonzero-input weight equals minimum Boolean ANF monomial degree
-- statement:
--   For a nonzero multilinear Boolean polynomial over F₂, choose a nonzero monomial of minimum degree. The input that is one exactly on that monomial makes the polynomial nonzero, and no input of smaller Hamming weight does. Thus the minimum nonzero-input weight equals the minimum degree among nonzero monomials. This is a structural lemma and does not claim a polynomial-time FBDD algorithm.
-- source:
--   P10 research on minimum-weight disagreement witnesses for read-once branching programs; Boolean-ANF structural lemma.

import Definitions.hex_25.hex_54.Def_P10AnfMinWeight

theorem P10AnfMinWeightTheorem {n : ℕ} (A : SparseBDD.Support n) (hA : A.Nonempty) : ∃ S ∈ A, P10AnfMinWeight.anfEval A (P10AnfMinWeight.indicator S) ≠ 0 ∧ P10AnfMinWeight.weight (P10AnfMinWeight.indicator S) = S.card ∧ (∀ T ∈ A, S.card ≤ T.card) ∧ ∀ y : SparseBDD.X n, P10AnfMinWeight.anfEval A y ≠ 0 → S.card ≤ P10AnfMinWeight.weight y := by sorry
