-- Prove2me | Theorems.hex_38.hex_1a.Thm_ProjectiveCayleyBacharachRicci_quadrilateral_quadrics_and_jacobians
-- name    : ProjectiveCayleyBacharachRicci.quadrilateral_quadrics_and_jacobians
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T08:00:07.725797+00:00
-- url     : https://prove2.me/theorems/381a01b0-8cbc-566a-9a6c-48912d8a8a14
-- title:
--   Quadrilateral quadrics and jacobians: Theorem 3 (Exact Quadrilateral Vanishing & Determinant Identities):
-- statement:
--   Theorem 3 (Exact Quadrilateral Vanishing & Determinant Identities):
--       For `Q_1(x,y) = b x(x - 1) - (a - 1) x y` and `Q_2(x,y) = a y(y - 1) - (b - 1) x y`,
--       both quadrics vanish on all four vertices `(0,0), (1,0), (0,1), (a,b)`, and the four
--       Jacobian determinants equal `a*b`, `-b*(a+b-1)`, `-a*(a+b-1)`, and `a*b*(a+b-1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.quadrilateral_quadrics_and_jacobians` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L41-L53

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.quadrilateral_quadrics_and_jacobians (a b : Int) :
    (b * a * (a - 1) - (a - 1) * a * b = 0) ∧
    (a * b * (b - 1) - (b - 1) * a * b = 0) ∧
    ((-b) * (-a) - 0 * 0 = a * b) ∧
    (b * (-(b - 1) - a) - (-(a - 1)) * 0 = -b * (a + b - 1)) ∧
    ((-(a - 1) - b) * a - 0 * (-(b - 1)) = -a * (a + b - 1)) ∧
    ((b * (2 * a - 1) - (a - 1) * b) * (a * (2 * b - 1) - (b - 1) * a) -
      (-(a - 1) * a) * (-(b - 1) * b) = a * b * (a + b - 1)) := by sorry
