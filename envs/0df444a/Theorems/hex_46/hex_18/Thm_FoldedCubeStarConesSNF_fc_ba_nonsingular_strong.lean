-- Prove2me | Theorems.hex_46.hex_18.Thm_FoldedCubeStarConesSNF_fc_ba_nonsingular_strong
-- name    : FoldedCubeStarConesSNF.fc_ba_nonsingular_strong
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:15:09.500878+00:00
-- url     : https://prove2.me/theorems/46188f9d-700c-54cb-9f29-31968be3e694
-- title:
--   Fc ba nonsingular strong: det BStar(A, 2) > 0 unconditionally for a >= 1, d >= 3, m >= 2, eps in {0, 1}
-- statement:
--   det BStar(A, 2) > 0 unconditionally for a >= 1, d >= 3, m >= 2, eps in {0, 1}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FoldedCubeStarConesSNF.fc_ba_nonsingular_strong` from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L304-L348

theorem FoldedCubeStarConesSNF.fc_ba_nonsingular_strong (a eps d m : Nat) (ha : 1 ≤ a) (hd : 3 ≤ d) (hm : 2 ≤ m) (he : eps ≤ 1) :
    eps * (a - 1) * ((d + 2) * (d + 2) * m) <
      2 ^ d * a * ((d + 3) * m - (d + 1)) + eps * (a - 1) * ((d + 1) * (d + 1)) := by sorry
