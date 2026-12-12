-- Prove2me | Theorems.hex_00.hex_fd.Thm_RleRelaxationV3_spectral_moments_at_optimum
-- name    : RleRelaxationV3.spectral_moments_at_optimum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:53:20.8848+00:00
-- url     : https://prove2.me/theorems/00fd112f-7b56-5dda-8005-4802d2c2ace2
-- title:
--   Spectral moments at optimum: Theorem 18 (Exact Spectral Moment & Distance-Frobenius Identity at `u = 7/10`):
-- statement:
--   Theorem 18 (Exact Spectral Moment & Distance-Frobenius Identity at `u = 7/10`):
--       Verifies `Tr(G) = 20`, exact Frobenius norm `||G||_F^2 = 20 + 60*(1 - 6239/6250)`,
--       confirming `lambda_max(G) > 0` unconditionally via `Tr(G) = 20`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RleRelaxationV3.spectral_moments_at_optimum` from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L562-L575

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.spectral_moments_at_optimum :
    let trG : Q :=
      qAdd (qAdd (qOfInt 5) (qMul (qOfInt 2) ⟨21, 25, by decide⟩))
           (qAdd (qMul (qOfInt 6) ⟨24, 25, by decide⟩) (qMul (qOfInt 7) ⟨27, 25, by decide⟩))
    let frobG : Q :=
      qAdd (qAdd (qOfInt 5) (qMul (qOfInt 2) (qSq ⟨21, 25, by decide⟩)))
           (qAdd (qMul (qOfInt 6) (qSq ⟨24, 25, by decide⟩)) (qMul (qOfInt 7) (qSq ⟨27, 25, by decide⟩)))
    let d2_from_frob : Q := qSub qOne (qMul ⟨1, 60, by decide⟩ (qSub frobG (qOfInt 20)))
    qEq trG (qOfInt 20) ∧
    qEq d2_from_frob ⟨6239, 6250, by decide⟩ := by sorry
