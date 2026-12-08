-- Prove2me | Theorems.hex_00.hex_cf.Thm_PPSLattice_FiniteCoins_discrete_gaussian_discarded_mass_le
-- name    : PPSLattice.FiniteCoins.discrete_gaussian_discarded_mass_le
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:26:24.433478+00:00
-- url     : https://prove2.me/theorems/00cfb4f7-1495-5162-8267-dedf48bc48e8
-- title:
--   Exponential probability bound for truncating the exact discrete Gaussian
-- statement:
--   For positive Gaussian width sigma and an integer cutoff k at least twice its square, the exact mission discrete Gaussian assigns probability at most four times two to the negative kth power to integers with absolute value at least k.
-- source:
--   Finite-coin realization of Construction 4.6 from Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, and its discrete Gaussian convention in §3.1.

import Definitions.hex_58.hex_31.Def_PPSLattice_dGauss
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem discrete_gaussian_discarded_mass_le (σ : ℝ) (hσ : 0 < σ) (k : ℕ)
    (hk : 2 * σ ^ 2 ≤ (k : ℝ)) :
    (((dGauss σ).map fun z : ℤ => decide (k ≤ z.natAbs)) true).toReal ≤ 4 * (1 / 2 : ℝ) ^ k := by sorry

end PPSLattice.FiniteCoins
