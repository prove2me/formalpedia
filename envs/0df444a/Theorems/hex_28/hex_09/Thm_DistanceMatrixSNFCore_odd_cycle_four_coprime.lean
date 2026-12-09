-- Prove2me | Theorems.hex_28.hex_09.Thm_DistanceMatrixSNFCore_odd_cycle_four_coprime
-- name    : DistanceMatrixSNFCore.odd_cycle_four_coprime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:45:43.486477+00:00
-- url     : https://prove2.me/theorems/28092b54-3e9a-5b7d-9e86-3eb046fa5cd4
-- title:
--   Odd cycle four coprime: 12. Odd-cycle inverse modulus coprimality: gcd(4, 2*r+1) = 1
-- statement:
--   12. Odd-cycle inverse modulus coprimality: gcd(4, 2*r+1) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.odd_cycle_four_coprime` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L111-L121

theorem DistanceMatrixSNFCore.odd_cycle_four_coprime (r : Nat) :
    Nat.gcd 4 (2 * r + 1) = 1 := by sorry
