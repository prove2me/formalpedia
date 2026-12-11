-- Prove2me | Theorems.hex_1a.hex_01.Thm_HypercubeStarConesSNF_hyp_star_ba_nonsingular_strong
-- name    : HypercubeStarConesSNF.hyp_star_ba_nonsingular_strong
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:17:12.674646+00:00
-- url     : https://prove2.me/theorems/1a010010-be49-5103-90c8-ec56636e89d6
-- title:
--   Hyp star ba nonsingular strong: Theorem 2.1(0d): Strong adjacency quotient B_Star(A, 2) never vanishes globally
-- statement:
--   Theorem 2.1(0d): Strong adjacency quotient B_Star(A, 2) never vanishes globally.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_ba_nonsingular_strong` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L255-L299

theorem HypercubeStarConesSNF.hyp_star_ba_nonsingular_strong (a d m : Nat) (ha : 1 ≤ a) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    (a - 1) * ((d + 1) * (d + 1) * m - d * d) < 2 ^ d * a * ((d + 2) * m - d) := by sorry
