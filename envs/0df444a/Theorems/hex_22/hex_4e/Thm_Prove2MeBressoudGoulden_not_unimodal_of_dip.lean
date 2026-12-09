-- Prove2me | Theorems.hex_22.hex_4e.Thm_Prove2MeBressoudGoulden_not_unimodal_of_dip
-- name    : Prove2MeBressoudGoulden.not_unimodal_of_dip
-- status  : Proved
-- author  : @tbxy09
-- created : 2026-12-09T14:25:13.007293+00:00
-- url     : https://prove2.me/theorems/224ed8da-8ec3-57b3-918d-15d3dbcd95b1
-- title:
--   A strict coefficient dip excludes unimodality
-- statement:
--   Let $p(q)=\sum_{k\ge0}c_kq^k$ be a polynomial with nonnegative integer coefficients. If
--
--   $$c_{11}<c_{10}\quad\text{and}\quad c_{11}<c_{12},$$
--
--   then the coefficient sequence is not unimodal. Unimodality means weak increase up to some index and weak decrease thereafter.
--
--   This criterion converts three local coefficient comparisons into a global obstruction to unimodality.
-- source:
--   Yassine Smara, A counterexample to the Bressoud–Goulden unimodality conjecture (2026), Theorem 2 and Section 2. https://github.com/1337isnot1337/solved-conjectures/blob/3dea54fb7c73a22ef50892cfe9905f10eac717c4/results/bressoud-goulden-unimodality/PROOF.md The implication following the coefficient table; formal lemma not_unimodal_of_dip in lean/Conjectures/BressoudGoulden/Lemmas.lean at the same revision.

import Definitions.hex_b3.hex_27.Def_Prove2MeBressoudGoulden
open Polynomial Prove2MeBressoudGoulden

theorem Prove2MeBressoudGoulden.not_unimodal_of_dip {p : ℕ[X]}
    (h₁ : p.coeff 11 < p.coeff 10)
    (h₂ : p.coeff 11 < p.coeff 12) : ¬ Unimodal p := by sorry
