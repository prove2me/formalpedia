-- Prove2me | Theorems.hex_0b.hex_ff.Thm_SandpileSharpHessianExt_discLapD_axial_barrier_exact
-- name    : SandpileSharpHessianExt.discLapD_axial_barrier_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:15:16.729237+00:00
-- url     : https://prove2.me/theorems/0bff074b-bb5a-5bde-91e3-8a73b40692fd
-- title:
--   Disc Lap D axial barrier exact: Theorem 5.1(iii) (Exact `d`-dimensional axial barrier Laplacian directly on `Z^d`):
-- statement:
--   Theorem 5.1(iii) (Exact `d`-dimensional axial barrier Laplacian directly on `Z^d`):
--   for EVERY dimension `d >= 1`, EVERY axis `i0 : Fin d`, EVERY background `h in Z`, EVERY axial radius `R in Z`,
--   and EVERY lattice site `x in Z^d`, the integer barrier `V(x) = (2d - 1 - h) * triInt(x i0 - R)`
--   (which satisfies `2 * V(x) = (2d - 1 - h) * (x i0 - R) * (x i0 - R - 1)`) obeys
--   `discLapD V x = 2 * d - 1 - h` identically across all of `Z^d`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SandpileSharpHessianExt.discLapD_axial_barrier_exact` from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L1297-L1345

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.discLapD_axial_barrier_exact
    {d : Nat} (i0 : Fin d) (h R : Int) (x : Fin d → Int) :
    let c_h : Int := 2 * (d : Int) - 1 - h
    let V : (Fin d → Int) → Int := fun y => c_h * triInt (y i0 - R)
    discLapD V x = c_h := by sorry
