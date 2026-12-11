-- Prove2me | Theorems.hex_0e.hex_db.Thm_HypercubeStarConesSNF_hyp_star_ba_nonsingular_cart_eps0
-- name    : HypercubeStarConesSNF.hyp_star_ba_nonsingular_cart_eps0
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:15:48.04687+00:00
-- url     : https://prove2.me/theorems/0edb635e-533f-5f07-8c39-35d27dde20f3
-- title:
--   Hyp star ba nonsingular cart eps0: Theorem 2.1(0a): Cartesian eps=0 adjacency quotient B_Star(A, 0) never vanishes (dm + d - 2m >= 2)
-- statement:
--   Theorem 2.1(0a): Cartesian eps=0 adjacency quotient B_Star(A, 0) never vanishes (dm + d - 2m >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_ba_nonsingular_cart_eps0` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L126-L131

theorem HypercubeStarConesSNF.hyp_star_ba_nonsingular_cart_eps0 (d m : Nat) (hd : 2 ≤ d) (_hm : 2 ≤ m) :
    2 + 2 * m ≤ d * m + d := by sorry
