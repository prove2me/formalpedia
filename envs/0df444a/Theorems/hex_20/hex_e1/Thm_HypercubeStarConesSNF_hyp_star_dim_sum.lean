-- Prove2me | Theorems.hex_20.hex_e1.Thm_HypercubeStarConesSNF_hyp_star_dim_sum
-- name    : HypercubeStarConesSNF.hyp_star_dim_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:16:42.733322+00:00
-- url     : https://prove2.me/theorems/20e1d2f4-6b49-57f6-aa74-dd5e12505597
-- title:
--   Hyp star dim sum: Vertex count V = a + 2^d (m + 1) >= 13 globally
-- statement:
--   Vertex count V = a + 2^d (m + 1) >= 13 globally.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_dim_sum` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L53-L58

theorem HypercubeStarConesSNF.hyp_star_dim_sum (a d m : Nat) (ha : 1 ≤ a) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    13 ≤ a + 2 ^ d * (m + 1) := by sorry
