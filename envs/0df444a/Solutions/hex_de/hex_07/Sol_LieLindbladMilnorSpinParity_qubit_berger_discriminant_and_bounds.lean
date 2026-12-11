-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.qubit_berger_discriminant_and_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:10:51.283908+00:00
-- url     : https://prove2.me/submissions/7d40c8be-c782-4eeb-a5a0-7f294faae5f7

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30
import Theorems.hex_89.hex_36.Thm_LieLindbladMilnorSpinParity_sq_nonneg

open LieLindbladMilnorSpinParity

theorem solution (lam : Int) (hlam : 0 < lam) :
    ((2 * lam * lam + 6 * lam + 1) * (2 * lam * lam + 6 * lam + 1)
      - 8 * lam * (2 * lam + 1) * (2 * lam + 1) =
      (2 * lam * lam - 2 * lam + 1) * (2 * lam * lam - 2 * lam + 1) + 8 * lam) ∧
    (0 < (2 * lam * lam - 2 * lam + 1) * (2 * lam * lam - 2 * lam + 1) + 8 * lam) ∧
    (2 * lam * 1 * 1 - (2 * lam * lam + 6 * lam + 1) * 1 + (2 * lam + 1) * (2 * lam + 1) = 2 * lam * lam) ∧
    (2 * lam * 2 * 2 - (2 * lam * lam + 6 * lam + 1) * 2 + (2 * lam + 1) * (2 * lam + 1) = -1) := by
  refine ⟨by grind, ?_, by grind, by grind⟩
  have hsq := sq_nonneg (2 * lam * lam - 2 * lam + 1)
  omega
