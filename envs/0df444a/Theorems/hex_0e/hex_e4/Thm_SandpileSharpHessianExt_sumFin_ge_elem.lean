-- Prove2me | Theorems.hex_0e.hex_e4.Thm_SandpileSharpHessianExt_sumFin_ge_elem
-- name    : SandpileSharpHessianExt.sumFin_ge_elem
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:14:35.275981+00:00
-- url     : https://prove2.me/theorems/0ee4a02e-a775-5a49-aca0-ef38bc64f67b
-- title:
--   Sum Fin ge elem (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.sumFin_ge_elem` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L719-L737

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.sumFin_ge_elem {n : Nat} {f : Fin n → Int} (hf : ∀ k, 0 ≤ f k) (i : Fin n) :
    f i ≤ sumFin n f := by sorry
