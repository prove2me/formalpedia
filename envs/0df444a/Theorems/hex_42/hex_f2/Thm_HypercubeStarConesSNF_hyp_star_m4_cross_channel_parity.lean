-- Prove2me | Theorems.hex_42.hex_f2.Thm_HypercubeStarConesSNF_hyp_star_m4_cross_channel_parity
-- name    : HypercubeStarConesSNF.hyp_star_m4_cross_channel_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:17:30.290598+00:00
-- url     : https://prove2.me/theorems/42f23c82-7286-54a8-8349-f7606ba5fb9d
-- title:
--   Hyp star m4 cross channel parity: Theorem 2.3: Cross-channel m=4 parity inversion between Tensor (odd d) and Strong (even d)
-- statement:
--   Theorem 2.3: Cross-channel m=4 parity inversion between Tensor (odd d) and Strong (even d).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_m4_cross_channel_parity` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L477-L511

theorem HypercubeStarConesSNF.hyp_star_m4_cross_channel_parity (s m : Nat) (hm : 2 ≤ m) :
    (s * s * m = 4 ↔ m = 4 ∧ s = 1) ∧
    ((s + 1) * (s + 1) * m = (s + 2) * (s + 2) ↔ m = 4 ∧ s = 0) := by sorry
