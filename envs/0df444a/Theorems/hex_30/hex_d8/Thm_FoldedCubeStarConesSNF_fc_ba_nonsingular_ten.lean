-- Prove2me | Theorems.hex_30.hex_d8.Thm_FoldedCubeStarConesSNF_fc_ba_nonsingular_ten
-- name    : FoldedCubeStarConesSNF.fc_ba_nonsingular_ten
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:14:34.890177+00:00
-- url     : https://prove2.me/theorems/30d8c7a7-0761-5b17-a9f4-05bd6758da62
-- title:
--   Fc ba nonsingular ten: det BStar(A, 1) > 0 unconditionally for a >= 1, d >= 3, m >= 2
-- statement:
--   det BStar(A, 1) > 0 unconditionally for a >= 1, d >= 3, m >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FoldedCubeStarConesSNF.fc_ba_nonsingular_ten` from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L287-L302

theorem FoldedCubeStarConesSNF.fc_ba_nonsingular_ten (a eps d m : Nat) (ha : 1 ≤ a) (hd : 3 ≤ d) (_hm : 2 ≤ m) (he : eps ≤ 1) :
    eps * (a - 1) * (d + 1) < 2 ^ (d + 1) * a := by sorry
