-- Prove2me | Theorems.hex_08.hex_3f.Thm_DistanceMatrixSNFCore_clique_det_cof_coprime
-- name    : DistanceMatrixSNFCore.clique_det_cof_coprime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:45:01.947057+00:00
-- url     : https://prove2.me/theorems/083fa8b5-8a84-5b4f-8c9f-3709506b297e
-- title:
--   Clique det cof coprime: 15. Clique determinant/cofactor coprimality: gcd(m - 1, m) = 1 for all m >= 1
-- statement:
--   15. Clique determinant/cofactor coprimality: gcd(m - 1, m) = 1 for all m >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.clique_det_cof_coprime` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L133-L144

theorem DistanceMatrixSNFCore.clique_det_cof_coprime (m : Nat) (hm : m ≥ 1) :
    Nat.gcd (m - 1) m = 1 := by sorry
