-- Prove2me | Theorems.hex_42.hex_c7.Thm_Airr_911T00_hyp_path_n5_th2_gt2
-- name    : Airr_911T00.hyp_path_n5_th2_gt2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:45:19.443211+00:00
-- url     : https://prove2.me/theorems/42c79a2b-a11c-50b1-a555-136c0417e625
-- title:
--   Hyp path n5 th2 gt2 (ARR-2026-6BQNHPEHCF911T00)
-- statement:
--   Formalized theorem `Airr_911T00.hyp_path_n5_th2_gt2` from **Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube-Path Cones** (`ARR-2026-6BQNHPEHCF911T00`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubePathConesSNFCore.lean` (`ARR-2026-6BQNHPEHCF911T00`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube", AIRR.SCIENCE record ARR-2026-6BQNHPEHCF911T00, https://airr.science/papers/ARR-2026-6BQNHPEHCF911T00/ (DOI: 10.5281/zenodo.24967525) — src/lean/HypercubePathConesSNFCore.lean#L208-L236

theorem Airr_911T00.hyp_path_n5_th2_gt2 (d : Nat) (hd : 2 ≤ d) :
    2 * ((d + 2) * (2 * d * d + 2 * d - 1)) < 2 ^ d * (4 * d * d + 6 * d - 3) := by sorry
