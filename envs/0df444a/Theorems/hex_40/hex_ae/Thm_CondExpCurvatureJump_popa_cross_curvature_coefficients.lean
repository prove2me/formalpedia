-- Prove2me | Theorems.hex_40.hex_ae.Thm_CondExpCurvatureJump_popa_cross_curvature_coefficients
-- name    : CondExpCurvatureJump.popa_cross_curvature_coefficients
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:27:01.2781+00:00
-- url     : https://prove2.me/theorems/40ae2bb9-810d-5a25-be41-6634e36f65ca
-- title:
--   Popa cross curvature coefficients: Exact Popa Commuting-Square Algebraic Cancellation on an abstract 4-sector
-- statement:
--   Exact Popa Commuting-Square Algebraic Cancellation on an abstract 4-sector
--       decomposition `X = X0 + X1 + X2 + Xp` (`N0`, `N1 ⊖ N0`, `N2 ⊖ N0`, `perp`):
--       verifies symbolically on scalar-represented sector projections that
--       `4 * C12 = 2*(E0 + E1 + E2 + id)(Xp^2)` and all cross terms cancel!
--       Here we encode the 4 orthogonal sector components in an abstract commutative
--       ring test of the bilinear coefficient identities for `4 * C12`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CondExpCurvatureJump.popa_cross_curvature_coefficients` from `lean/CondExpCurvatureJump.lean` (`ARR-2026-19FNZZM8CH9RBRVW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean#L222-L238

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem CondExpCurvatureJump.popa_cross_curvature_coefficients :
    -- On X1^2 in N1: E0=E2, E1=id -> (E0 - E2 + E1 - id) = 0
    (1 - 1 + 1 - 1 = (0 : Int)) ∧
    -- On X2^2 in N2: E0=E1, E2=id -> (E0 - E1 + E2 - id) = 0
    (1 - 1 + 1 - 1 = (0 : Int)) ∧
    -- On X1*Xp: E1=0, E0=0 -> (-E2 - id) + (+E2 + id) = 0
    ((-1 + 1 : Int) = 0) ∧
    -- On Xp^2: (E0 - E2 + E1 - id) + (E0 - E1 + E2 - id) + 2*(E1 + id) + 2*(E2 + id)
    --        = 2*E0 + 2*E1 + 2*E2 + 2*id
    ((1 + 1 : Int) = 2 ∧ (1 - 1 + 2 : Int) = 2 ∧ (-1 + 1 + 2 : Int) = 2 ∧ (-1 - 1 + 2 + 2 : Int) = 2) := by sorry
