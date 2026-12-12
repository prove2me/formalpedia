-- Prove2me | Theorems.hex_2f.hex_1a.Thm_SandpileSharpHessianExt_w5_continuous_family_admissible
-- name    : SandpileSharpHessianExt.w5_continuous_family_admissible
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:12:41.480795+00:00
-- url     : https://prove2.me/theorems/2f1a9026-024f-5049-9050-1b55c3d6dcf8
-- title:
--   W5 continuous family admissible: Universal verification of the continuous 1-parameter family `W5(delta)` for every `0 < delta < 1/12`
-- statement:
--   Universal verification of the continuous 1-parameter family `W5(delta)` for every `0 < delta < 1/12`
--   (scaled by `S = 8 * K` with `0 < 3 * d < 2 * K`, i.e., `delta = d / (8 * K) < 1/12`):
--   proves that `gW5` satisfies all 13 site lower bounds `quadForm2D <= 2 S gW5`, all 5 superharmonicity
--   conditions `discLap2D gW5 <= 0`, all 5 remaining inequalities of `P_2^{ext, alpha}` STRICTLY,
--   and `3 alpha + gamma + 2 beta = -3 S - 3 d < -3 S` (approaching `-3^-` as `delta -> 0^+`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SandpileSharpHessianExt.w5_continuous_family_admissible` from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L537-L601

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.w5_continuous_family_admissible
    (K d : Int) (hK : 1 ≤ K) (hd_pos : 0 < d) (hd_hi : 3 * d < 2 * K) :
    let S := 8 * K
    let α := -5 * K
    let β := -4 * K - d
    let γ := -K - d
    let b1 := K
    let b2 := -d
    let g : Int × Int → Int := fun p => gW5 p.1 p.2
    -- All five other inequalities of P_2^{ext, alpha} hold strictly, while 3a+g+2b < -3S:
    (-S < α) ∧ (-S < 2 * γ) ∧ (-2 * S < α + γ + 2 * β) ∧ (0 < α + γ - 2 * β) ∧
    (-S < 3 * α + γ - 2 * β) ∧ (3 * α + γ + 2 * β < -3 * S) ∧
    -- Slope in [-1/2, 1/2]^2 and g(0,0) = 0:
    (-S ≤ 2 * b1) ∧ (2 * b1 ≤ S) ∧ (-S ≤ 2 * b2) ∧ (2 * b2 ≤ S) ∧ (g (0, 0) = 0) ∧
    -- Superharmonic on all 5 sites of |p|^2 <= 1:
    (discLap2D g (0, 0) ≤ 0 ∧ discLap2D g (1, 0) ≤ 0 ∧ discLap2D g (-1, 0) ≤ 0 ∧
     discLap2D g (0, 1) ≤ 0 ∧ discLap2D g (0, -1) ≤ 0) ∧
    -- Quadratic lower bound at all 13 sites of |p|^2 <= 4:
    (quadForm2D α β γ b1 b2 (0, 0) ≤ 2 * S * g (0, 0) ∧
     quadForm2D α β γ b1 b2 (1, 0) ≤ 2 * S * g (1, 0) ∧
     quadForm2D α β γ b1 b2 (-1, 0) ≤ 2 * S * g (-1, 0) ∧
     quadForm2D α β γ b1 b2 (0, 1) ≤ 2 * S * g (0, 1) ∧
     quadForm2D α β γ b1 b2 (0, -1) ≤ 2 * S * g (0, -1) ∧
     quadForm2D α β γ b1 b2 (1, -1) ≤ 2 * S * g (1, -1) ∧
     quadForm2D α β γ b1 b2 (-1, 1) ≤ 2 * S * g (-1, 1) ∧
     quadForm2D α β γ b1 b2 (1, 1) ≤ 2 * S * g (1, 1) ∧
     quadForm2D α β γ b1 b2 (-1, -1) ≤ 2 * S * g (-1, -1) ∧
     quadForm2D α β γ b1 b2 (2, 0) ≤ 2 * S * g (2, 0) ∧
     quadForm2D α β γ b1 b2 (-2, 0) ≤ 2 * S * g (-2, 0) ∧
     quadForm2D α β γ b1 b2 (0, 2) ≤ 2 * S * g (0, 2) ∧
     quadForm2D α β γ b1 b2 (0, -2) ≤ 2 * S * g (0, -2)) := by sorry
