-- Prove2me | Theorems.hex_1f.hex_d0.Thm_StrassenSpectrumObstruction_mul_ringSum
-- name    : StrassenSpectrumObstruction.mul_ringSum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:39:31.417827+00:00
-- url     : https://prove2.me/theorems/1fd0a83a-0370-52b0-8033-48567c0340fc
-- title:
--   Mul ring Sum (ARR-2026-3777A0KH3T81X8ZP)
-- statement:
--   Formalized theorem `StrassenSpectrumObstruction.mul_ringSum` from **Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation** (`ARR-2026-3777A0KH3T81X8ZP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StrassenSpectrumObstruction.lean` (`ARR-2026-3777A0KH3T81X8ZP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean#L248-L256

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem StrassenSpectrumObstruction.mul_ringSum {K : Type} (R : CommRingOps K) (c : K) :
    ∀ (n : Nat) (f : Fin n → K),
      R.mul c (ringSum R n f) = ringSum R n (fun i => R.mul c (f i)) := by sorry
