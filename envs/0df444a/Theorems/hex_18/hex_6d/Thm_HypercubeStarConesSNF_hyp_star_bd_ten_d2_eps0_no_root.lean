-- Prove2me | Theorems.hex_18.hex_6d.Thm_HypercubeStarConesSNF_hyp_star_bd_ten_d2_eps0_no_root
-- name    : HypercubeStarConesSNF.hyp_star_bd_ten_d2_eps0_no_root
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:16:05.861317+00:00
-- url     : https://prove2.me/theorems/186de80f-5000-5aff-a927-a004ce1ce405
-- title:
--   Hyp star bd ten d2 eps0 no root: Theorem 2.1(2b): At d=2, theta=1, eps=0, exact det B_Star(D, 1) = 8*(2*a-3)*(m-1) != 0 for all m >= 2
-- statement:
--   Theorem 2.1(2b): At d=2, theta=1, eps=0, exact det B_Star(D, 1) = 8*(2*a-3)*(m-1) != 0 for all m >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_bd_ten_d2_eps0_no_root` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L301-L325

theorem HypercubeStarConesSNF.hyp_star_bd_ten_d2_eps0_no_root (a m : Nat) (hm : 2 ≤ m) :
    8 * a * (m - 1) ≠ 12 * (m - 1) ∧ 16 * a * (m - 1) ≠ 24 * (m - 1) := by sorry
