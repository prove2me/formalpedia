-- Prove2me | Theorems.hex_3d.hex_bb.Thm_StrassenSpectrumObstruction_naive_cubic_divergence_identity
-- name    : StrassenSpectrumObstruction.naive_cubic_divergence_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:40:36.083625+00:00
-- url     : https://prove2.me/theorems/3dbbefa9-e1e3-5135-9dbd-bca89ca6e270
-- title:
--   Naive cubic divergence identity: Theorem 3.1b (Exact cubic divergence identity for `T_m = <m,1,1> ⊕ <1,m,1> ⊕ <1,1,m>`):
-- statement:
--   Theorem 3.1b (Exact cubic divergence identity for `T_m = <m,1,1> ⊕ <1,m,1> ⊕ <1,1,m>`):
--       `(2m + 1)^3 - 27 m^2 = (m - 1)^2 (8m + 1) ≥ 0`, strictly positive for every `m ≥ 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StrassenSpectrumObstruction.naive_cubic_divergence_identity` from `lean/StrassenSpectrumObstruction.lean` (`ARR-2026-3777A0KH3T81X8ZP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean#L471-L509

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem StrassenSpectrumObstruction.naive_cubic_divergence_identity (m : Int) :
    (2 * m + 1) ^ 3 - 27 * m ^ 2 = (m - 1) ^ 2 * (8 * m + 1) ∧
    (2 ≤ m → 27 * m ^ 2 < (2 * m + 1) ^ 3) := by sorry
