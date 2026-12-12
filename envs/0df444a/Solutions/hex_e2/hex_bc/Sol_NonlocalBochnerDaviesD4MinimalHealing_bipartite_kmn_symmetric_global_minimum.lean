-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.bipartite_kmn_symmetric_global_minimum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:04:59.494591+00:00
-- url     : https://prove2.me/submissions/98ac53c9-822a-4136-bb1b-f3a43081208b

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X
import Theorems.hex_14.hex_3e.Thm_NonlocalBochnerDaviesD4MinimalHealing_mul_nonneg_int
import Theorems.hex_32.hex_4f.Thm_NonlocalBochnerDaviesD4MinimalHealing_sq_nonneg_int

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (m n : Int) (hm : m ≥ 1) (hmn : n ≥ m) :
    let D := m * m + n * n
    let numB := (m - n) * D + 4 * n
    let numA := (n - m) * D + 4 * m
    D > 0 ∧
    -- (1) kappa_B <= (3n - m)/4  <=>  (3n - m)*D - numB = 2*((2n - m)*D - 2n) >= 0
    (3 * n - m) * D - numB = 2 * ((2 * n - m) * D - 2 * n) ∧
    (3 * n - m) * D - numB ≥ 0 ∧
    -- (2) kappa_B <= kappa_A     <=>  numA - numB = 2*(n - m)*(D - 2) >= 0
    numA - numB = 2 * (n - m) * (D - 2) ∧
    numA - numB ≥ 0 ∧
    -- (3) kappa_B <= (3m - n)/4  <=>  (3m - n)*D - numB = 2*(m*D - 2*n) >= 0
    (3 * m - n) * D - numB = 2 * (m * D - 2 * n) ∧
    (3 * m - n) * D - numB ≥ 0 ∧
    -- (4) Balanced m = n: numB = 4*m and 4*D = 8*m^2 (ratio 1/(2m))
    (n = m → numB = 4 * m ∧ 4 * D = 8 * m * m) ∧
    -- (5) Star slice m = 1 (with d = n + 1): numB = -(n+1)*((n+1)^2 - 4*(n+1) + 2)
    (m = 1 → numB = -(n + 1) * ((n + 1) * (n + 1) - 4 * (n + 1) + 2) ∧
             D = (n + 1) * (n + 1) - 2 * (n + 1) + 2) := by
  have hm2 : m * m ≥ 1 := by
    have h1 : 0 ≤ (m - 1) * (m + 1) := mul_nonneg_int (by omega) (by omega)
    have heq : m * m - 1 = (m - 1) * (m + 1) := by grind
    omega
  have hn2 : n * n ≥ 1 := by
    have h1 : 0 ≤ (n - 1) * (n + 1) := mul_nonneg_int (by omega) (by omega)
    have heq : n * n - 1 = (n - 1) * (n + 1) := by grind
    omega
  have hDge2 : m * m + n * n ≥ 2 := by omega
  refine ⟨by omega, by grind, ?_, by grind, ?_, by grind, ?_, ?_, ?_⟩
  · have h1 : 0 ≤ (n - m) * (m * m + n * n) := mul_nonneg_int (by omega) (by omega)
    have h2 : 0 ≤ n * (m * m + n * n - 2) := mul_nonneg_int (by omega) (by omega)
    have heq : (3 * n - m) * (m * m + n * n) - ((m - n) * (m * m + n * n) + 4 * n)
             = 2 * ((n - m) * (m * m + n * n) + n * (m * m + n * n - 2)) := by grind
    omega
  · have h1 : 0 ≤ (n - m) * (m * m + n * n - 2) := mul_nonneg_int (by omega) (by omega)
    have heq : ((n - m) * (m * m + n * n) + 4 * m) - ((m - n) * (m * m + n * n) + 4 * n)
             = 2 * ((n - m) * (m * m + n * n - 2)) := by grind
    omega
  · -- Prove m*(m^2 + n^2) >= 2*n for all n >= m >= 1:
    -- m*(m^2 + n^2) - 2*n = m*(m^2 - 1) + (m - 1)*n^2 + (n - 1)^2 + (m - 1) >= 0!
    have h1 : 0 ≤ m * (m * m - 1) := mul_nonneg_int (by omega) (by omega)
    have h2 : 0 ≤ (m - 1) * (n * n) := mul_nonneg_int (by omega) (by omega)
    have h3 : 0 ≤ (n - 1) * (n - 1) := sq_nonneg_int (n - 1)
    have heq : (3 * m - n) * (m * m + n * n) - ((m - n) * (m * m + n * n) + 4 * n)
             = 2 * (m * (m * m - 1) + (m - 1) * (n * n) + (n - 1) * (n - 1) + (m - 1)) := by grind
    omega
  · intro heq; subst heq; exact ⟨by grind, by grind⟩
  · intro hm1; subst hm1; exact ⟨by grind, by grind⟩
