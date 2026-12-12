-- Prove2me | Theorems.hex_46.hex_1c.Thm_FoldedCubeStarConesSNF_fc_bd_strong_d3_corridors
-- name    : FoldedCubeStarConesSNF.fc_bd_strong_d3_corridors
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:13:23.505588+00:00
-- url     : https://prove2.me/theorems/461c6629-9642-578e-8449-bf246002a3da
-- title:
--   Fc bd strong d3 corridors: Strong theta=2 d=3 corridors: eps=0 in (1,2) for m>=2, eps=1 in (5,6) for m>=5
-- statement:
--   Strong theta=2 d=3 corridors: eps=0 in (1,2) for m>=2, eps=1 in (5,6) for m>=5.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FoldedCubeStarConesSNF.fc_bd_strong_d3_corridors` from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L485-L489

theorem FoldedCubeStarConesSNF.fc_bd_strong_d3_corridors (m : Nat) (hm : 2 ≤ m) :
    (1 * (23 * m - 36) < 3 * (13 * m - 20) ∧ 3 * (13 * m - 20) < 2 * (23 * m - 36)) ∧
    (5 ≤ m → 5 * (7 * m - 12) < 3 * (13 * m - 20) ∧ 3 * (13 * m - 20) < 6 * (7 * m - 12)) := by sorry
