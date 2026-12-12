-- Prove2me | Theorems.hex_34.hex_2e.Thm_SandpileSharpHessianExt_quadForm2D_superharmonic_iff
-- name    : SandpileSharpHessianExt.quadForm2D_superharmonic_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:14:00.022616+00:00
-- url     : https://prove2.me/theorems/342ef70a-3d0f-5985-bca0-d7fdae5b2c67
-- title:
--   Quad Form2 D superharmonic iff: Universal characterization: a 2D quadratic function `quadForm2D` is discrete-superharmonic on all of `Z^2`
-- statement:
--   Universal characterization: a 2D quadratic function `quadForm2D` is discrete-superharmonic on all of `Z^2`
--   if and only if its trace satisfies `alpha + gamma <= 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SandpileSharpHessianExt.quadForm2D_superharmonic_iff` from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L112-L123

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.quadForm2D_superharmonic_iff (α β γ b1 b2 : Int) :
    (∀ p : Int × Int, discLap2D (quadForm2D α β γ b1 b2) p ≤ 0) ↔ α + γ ≤ 0 := by sorry
