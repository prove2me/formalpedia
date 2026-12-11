-- Prove2me | Theorems.hex_02.hex_c3.Thm_Airr_911T00_hyp_path_theta0_cs_bound
-- name    : Airr_911T00.hyp_path_theta0_cs_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:44:42.09796+00:00
-- url     : https://prove2.me/theorems/02c35d8a-ccad-5ce2-86be-9e2a42d20d0f
-- title:
--   Hyp path theta0 cs bound (ARR-2026-6BQNHPEHCF911T00)
-- statement:
--   Formalized theorem `Airr_911T00.hyp_path_theta0_cs_bound` from **Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube-Path Cones** (`ARR-2026-6BQNHPEHCF911T00`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubePathConesSNFCore.lean` (`ARR-2026-6BQNHPEHCF911T00`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube", AIRR.SCIENCE record ARR-2026-6BQNHPEHCF911T00, https://airr.science/papers/ARR-2026-6BQNHPEHCF911T00/ (DOI: 10.5281/zenodo.24967525) — src/lean/HypercubePathConesSNFCore.lean#L81-L102

theorem Airr_911T00.hyp_path_theta0_cs_bound (d n : Nat) (hd : 2 ≤ d) (hn : 3 ≤ n) :
    2 * ((d + 4) * n - 2) < 2 ^ d * (n * n) := by sorry
