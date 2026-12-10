-- Prove2me | Theorems.hex_34.hex_e7.Thm_ProjectiveCayleyBacharachRicci_quadrilateral_hessian_gram
-- name    : ProjectiveCayleyBacharachRicci.quadrilateral_hessian_gram
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T08:00:44.388845+00:00
-- url     : https://prove2.me/theorems/34e71685-8e44-5eda-9aa2-4e8f7dd07ebf
-- title:
--   Quadrilateral hessian gram: Theorem 7 (Exact 2x2 Hessian-Gram Matrix for General Quadrilateral):
-- statement:
--   Theorem 7 (Exact 2x2 Hessian-Gram Matrix for General Quadrilateral):
--       For `Q_1 = b x(x-1) - (a-1) x y` and `Q_2 = a y(y-1) - (b-1) x y`,
--       `H_1 = [[2b, -(a-1)], [-(a-1), 0]]` and `H_2 = [[0, -(b-1)], [-(b-1), 2a]]` satisfy
--       `Tr(H_1^2) = 4 b^2 + 2(a-1)^2`, `Tr(H_1 H_2) = 2(a-1)(b-1)`, `Tr(H_2^2) = 4 a^2 + 2(b-1)^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.quadrilateral_hessian_gram` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L140-L151

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.quadrilateral_hessian_gram (a b : Int) :
    (2 * b) * (2 * b) + (-(a - 1)) * (-(a - 1)) + (-(a - 1)) * (-(a - 1)) + 0 * 0 =
      4 * (b * b) + 2 * ((a - 1) * (a - 1)) ∧
    (2 * b) * 0 + (-(a - 1)) * (-(b - 1)) + (-(a - 1)) * (-(b - 1)) + 0 * (2 * a) =
      2 * ((a - 1) * (b - 1)) ∧
    0 * 0 + (-(b - 1)) * (-(b - 1)) + (-(b - 1)) * (-(b - 1)) + (2 * a) * (2 * a) =
      4 * (a * a) + 2 * ((b - 1) * (b - 1)) := by sorry
