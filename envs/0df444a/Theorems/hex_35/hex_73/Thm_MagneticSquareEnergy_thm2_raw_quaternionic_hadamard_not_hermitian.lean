-- Prove2me | Theorems.hex_35.hex_73.Thm_MagneticSquareEnergy_thm2_raw_quaternionic_hadamard_not_hermitian
-- name    : MagneticSquareEnergy.thm2_raw_quaternionic_hadamard_not_hermitian
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:33:55.244658+00:00
-- url     : https://prove2.me/theorems/3573d651-a770-507e-bd3b-ababe4136609
-- title:
--   Thm2 raw quaternionic hadamard not hermitian: Theorem 2 (Raw Quaternionic Hadamard Product Fails Hermiticity)
-- statement:
--   Theorem 2 (Raw Quaternionic Hadamard Product Fails Hermiticity).
--     For the two `2 x 2` quaternionic PSD matrices `X = [[1, i], [-i, 1]]` and
--     `Y = [[1, j], [-j, 1]]`, the off-diagonal entries of `X o Y` are
--     `(X o Y)_12 = i * j = k` and `(X o Y)_21 = (-i) * (-j) = k`, which fail
--     `(X o Y)_21 = conj((X o Y)_12) = -k`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticSquareEnergy.thm2_raw_quaternionic_hadamard_not_hermitian` from `src/lean/MagneticSquareEnergyCore.lean` (`ARR-2026-79FFJPHXJX8QER27`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quaternionic Doubly Nonnegative Lifting, Weighted Vector-Chromatic Square-Energy Laws, and Real-vs-Complex Frustration Separation", AIRR.SCIENCE record ARR-2026-79FFJPHXJX8QER27, https://airr.science/papers/ARR-2026-79FFJPHXJX8QER27/ (DOI: 10.5281/zenodo.24731665) â€” src/lean/MagneticSquareEnergyCore.lean#L113-L127

import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat

theorem MagneticSquareEnergy.thm2_raw_quaternionic_hadamard_not_hermitian :
    let qi : ZQuat := ⟨0, 1, 0, 0⟩
    let qj : ZQuat := ⟨0, 0, 1, 0⟩
    let qk : ZQuat := ⟨0, 0, 0, 1⟩
    ZQuat.mul qi qj = qk ∧
    ZQuat.mul (ZQuat.conj qi) (ZQuat.conj qj) = qk ∧
    ZQuat.mul (ZQuat.conj qi) (ZQuat.conj qj) ≠ ZQuat.conj (ZQuat.mul qi qj) := by sorry
