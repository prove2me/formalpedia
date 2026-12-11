-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.sun_fund_cartan_free_survival_and_jump
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:11:41.587103+00:00
-- url     : https://prove2.me/submissions/31537fa0-6399-4f8c-833f-37d0bd99e829

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (N : Int) (hN : 2 ≤ N) :
    (N * N - 2 * N + 4 = (N - 1) * (N - 1) + 3) ∧
    (4 ≤ N * N - 2 * N + 4) ∧
    ((N * N + 2) - (N * N - 2 * N + 4) = 2 * (N - 1)) := by
  have h2 : 1 ≤ (N - 1) * (N - 1) := by
    have := Int.mul_nonneg (show 0 ≤ N - 2 by omega) (show 0 ≤ N by omega)
    have heq : (N - 2) * N = (N - 1) * (N - 1) - 1 := by grind
    omega
  refine ⟨by grind, by grind, by grind⟩
