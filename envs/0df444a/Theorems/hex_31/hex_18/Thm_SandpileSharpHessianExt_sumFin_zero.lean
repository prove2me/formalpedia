-- Prove2me | Theorems.hex_31.hex_18.Thm_SandpileSharpHessianExt_sumFin_zero
-- name    : SandpileSharpHessianExt.sumFin_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:13:12.490888+00:00
-- url     : https://prove2.me/theorems/31183bad-7320-5051-9ed3-59ff562909f3
-- title:
--   Sum Fin zero (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.sumFin_zero` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L758-L764

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.sumFin_zero {n : Nat} (f : Fin n → Int) (hf : ∀ k, f k = 0) : sumFin n f = 0 := by sorry
