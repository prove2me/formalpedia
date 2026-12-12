-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.rook_graph_km_km_exact_global_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:05:33.041688+00:00
-- url     : https://prove2.me/submissions/90273b53-fe42-45e4-acf7-51a3d0ef7012

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X
import Theorems.hex_14.hex_3e.Thm_NonlocalBochnerDaviesD4MinimalHealing_mul_nonneg_int

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (m : Int) (hm : m ≥ 2) :
    -- Cleared by 4*m^2:
    let e1 := (m - 2) * m * m + 4
    let e2 := (m + 2) * m * m
    let e3 := 3 * m * m * m
    -- Antisymmetric row sum check (cleared by 4):
    (5 * m - 4) - 2 - 4 * (m - 2) = m + 2 ∧
    -- Standard row sum check (cleared by 4):
    (5 * m - 4) - 2 + 4 - 2 * (m - 1) = 3 * m ∧
    -- Strict eigenvalue ordering e1 < e2 < e3 for ALL m >= 2:
    e2 - e1 = 4 * (m * m - 1) ∧
    e1 < e2 ∧
    e2 < e3 ∧
    -- 1x1 off-diagonal block lower bound (2*R_a + R_b - R_c)/2 + T/(2*1) = (m-1) + (m-2)/4 = (5m-6)/4 >= (m+2)/4 for m>=2:
    5 * m - 6 ≥ m + 2 := by
  have hm2 : m * m ≥ 4 := by
    have h1 : 0 ≤ (m - 2) * (m + 2) := mul_nonneg_int (by omega) (by omega)
    have heq : m * m - 4 = (m - 2) * (m + 2) := by grind
    omega
  have hm3 : m * m * m ≥ 2 * (m * m) := by
    have h1 : 0 ≤ (m - 2) * (m * m) := mul_nonneg_int (by omega) (by omega)
    have heq : m * m * m - 2 * (m * m) = (m - 2) * (m * m) := by grind
    omega
  refine ⟨by omega, by omega, by grind, ?_, ?_, by omega⟩
  · have heq : (m + 2) * m * m - ((m - 2) * m * m + 4) = 4 * (m * m) - 4 := by grind
    omega
  · have heq : 3 * m * m * m - (m + 2) * m * m = 2 * (m * m * m - m * m) := by grind
    omega
