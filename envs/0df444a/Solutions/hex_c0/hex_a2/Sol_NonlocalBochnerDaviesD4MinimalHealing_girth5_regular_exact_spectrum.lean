-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.girth5_regular_exact_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:03:58.249486+00:00
-- url     : https://prove2.me/submissions/7348132e-b29e-4b14-a39d-081fda31b9ac

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X
import Theorems.hex_14.hex_3e.Thm_NonlocalBochnerDaviesD4MinimalHealing_mul_nonneg_int

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (r d : Int) (hr : r ≥ 2) (hd : d ≥ 5) :
    -- Cleared eigenvalue on 1 (multiplied by 2*d):
    d * (2 - r) + (r * d - 2 * d + 2) = 2 ∧
    -- Strict dominance: (1 - r/2) < 1/d  <=>  d*(2 - r) < 2
    d * (2 - r) < 2 ∧
    -- Strict dominance against 1x1 off-diagonal blocks (r/2): 2 - r < r
    2 - r < r ∧
    -- Specializations: r = 2 => 2 - r = 0; r = 3 => 2 - r = -1 (i.e. -1/2)
    (r = 2 → 2 - r = 0) ∧
    (r = 3 → 2 - r = -1) ∧
    -- Strictly negative for ALL r >= 3:
    (r ≥ 3 → 2 - r < 0) := by
  refine ⟨by grind, ?_, by omega, by omega, by omega, by omega⟩
  have hle : 2 - r ≤ 0 := by omega
  have hprod : d * (2 - r) ≤ 0 := by
    have hnonneg : 0 ≤ d * (r - 2) := mul_nonneg_int (by omega) (by omega)
    have heq : d * (2 - r) = -(d * (r - 2)) := by grind
    omega
  omega
