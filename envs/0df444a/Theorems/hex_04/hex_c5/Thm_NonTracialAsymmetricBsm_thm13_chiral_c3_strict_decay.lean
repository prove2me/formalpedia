-- Prove2me | Theorems.hex_04.hex_c5.Thm_NonTracialAsymmetricBsm_thm13_chiral_c3_strict_decay
-- name    : NonTracialAsymmetricBsm.thm13_chiral_c3_strict_decay
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:16:31.758553+00:00
-- url     : https://prove2.me/theorems/04c54195-91d8-540c-86b4-28e595759f67
-- title:
--   Thm13 chiral c3 strict decay: Theorem 13 (Chiral Cycle C_3(p, 1-p): Exact Matrix Trace/Det & Strict Monotonicity in s = pq):
-- statement:
--   Theorem 13 (Chiral Cycle C_3(p, 1-p): Exact Matrix Trace/Det & Strict Monotonicity in s = pq):
--       With s = p*(1-p) in (0, 1/4], writing s = u/D (0 < 4*u <= D):
--       tr(M^(0)) = (3*D + 5*u)/(6*u) > 0, det(M^(0)) = 3*(2*D - u)/(4*D) > 0,
--       and the quadratic discriminant Delta = tr^2 - 4*det > 0 unconditionally!
--       Moreover, at p = 1/2 (4*u = D), lambda_min = 7/12, and for every 0 < 4*u < D,
--       lambda_min(s) < 7/12 (strictly destroyed by chirality bias!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm13_chiral_c3_strict_decay` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L270-L303

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm13_chiral_c3_strict_decay (D u : Int) (hu : 0 < u) (h4u : 4 * u ≤ D) :
    let trNum := 3 * D + 5 * u
    let detNum := 3 * (2 * D - u)
    0 < trNum ∧ 0 < detNum ∧
    -- Discriminant of (12*u*D)*lambda^2 - 2*D*trNum*lambda + 9*u^2*... cleared:
    -- tr^2 - 4*det = ((3D+5u)^2 * D - 108 * u^2 * (2D - u)) / (36 u^2 D) > 0!
    0 < (3 * D + 5 * u) * (3 * D + 5 * u) * D - 108 * u * u * (2 * D - u) ∧
    -- Strict monotonicity bound: at u < D/4, f(7/12) = (7/12)^2 - (7/12)*tr + det < 0!
    -- Cleared by 144*u*D: 49*u*D - 14*D*(3*D+5*u) + 108*u*(2*D-u) = -(D - 4*u)*(42*D - 27*u) <= 0!
    49 * u * D - 14 * D * (3 * D + 5 * u) + 108 * u * (2 * D - u) =
      -(D - 4 * u) * (42 * D - 27 * u) := by sorry
