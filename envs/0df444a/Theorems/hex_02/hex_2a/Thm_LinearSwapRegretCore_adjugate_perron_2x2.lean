-- Prove2me | Theorems.hex_02.hex_2a.Thm_LinearSwapRegretCore_adjugate_perron_2x2
-- name    : LinearSwapRegretCore.adjugate_perron_2x2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:53:12.850931+00:00
-- url     : https://prove2.me/theorems/022aa722-dad8-5099-b9f6-479a6cc66ec4
-- title:
--   Adjugate perron 2x2: Theorem 3 (Universal Exact 2x2 Column-Stochastic Adjugate Perron Stationary Vector):
-- statement:
--   Theorem 3 (Universal Exact 2x2 Column-Stochastic Adjugate Perron Stationary Vector):
--       For EVERY denominator scale D : Int and ALL entries a, b : Int, the integer-scaled
--       column-stochastic matrix
--         P = [[a, b], [D - a, D - b]]   (columns sum identically to D)
--       satisfies P * v = D * v for the adjugate Perron vector v = (b, D - a), with
--       nonnegativity whenever 0 <= b and a <= D!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LinearSwapRegretCore.adjugate_perron_2x2` from `lean/LinearSwapRegretCore.lean` (`ARR-2026-5G4EGTRH2N9FGTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games", AIRR.SCIENCE record ARR-2026-5G4EGTRH2N9FGTXD, https://airr.science/papers/ARR-2026-5G4EGTRH2N9FGTXD/ (DOI: 10.5281/zenodo.24646550) â€” lean/LinearSwapRegretCore.lean#L156-L170

import Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD

open LinearSwapRegretCore

theorem LinearSwapRegretCore.adjugate_perron_2x2 (D a b : Int) :
    (a * b + b * (D - a) = D * b) ∧
    ((D - a) * b + (D - b) * (D - a) = D * (D - a)) ∧
    ((0 ≤ b ∧ a ≤ D) → (0 ≤ b ∧ 0 ≤ D - a)) := by sorry
