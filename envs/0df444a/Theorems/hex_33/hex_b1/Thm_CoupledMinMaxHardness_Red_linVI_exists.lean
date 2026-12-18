-- Prove2me | Theorems.hex_33.hex_b1.Thm_CoupledMinMaxHardness_Red_linVI_exists
-- name    : CoupledMinMaxHardness.Red.linVI_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:33:12.963738+00:00
-- url     : https://prove2.me/theorems/33b1ff41-f017-5f5e-9352-793498738d80
-- title:
--   Exact solutions of affine variational inequalities on the cube
-- statement:
--   For every matrix $D\in\mathbb R^{d\times d}$ and vector $c\in\mathbb R^d$ there is $z\in[0,1]^d$ with
--
--   $$
--   (Dz+c)^\top(z'-z)\ge 0\qquad\text{for all } z'\in[0,1]^d.
--   $$
--
--   This is the Hartman–Stampacchia existence theorem for the affine operator $z\mapsto Dz+c$ on the cube; it follows from Brouwer's theorem applied to $z\mapsto\Pi_{[0,1]^d}(z-(Dz+c))$. The hardness reductions use it to show that their local min-max and GDA instances always have solutions.
--
--   **Formalization Note** Vectors are functions `Fin d → ℝ`, `dot` is the inner product and `cube d` is $[0,1]^d$.
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, used in the proofs of Theorems 3.1 and 3.2 (existence of solutions of LinVI, p. 13)

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.Red

/-- Every affine variational inequality on the cube has an exact solution: for every
`D ∈ ℝ^{d×d}` and `c ∈ ℝ^d` there is `z ∈ [0,1]^d` with `(Dz + c)ᵀ(z′ − z) ≥ 0` for all
`z′ ∈ [0,1]^d` (Hartman–Stampacchia, via Brouwer's theorem for `z ↦ Π_{[0,1]^d}(z − (Dz + c))`). -/
theorem linVI_exists {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) :
    ∃ z ∈ cube d, ∀ z' ∈ cube d, 0 ≤ dot (D *ᵥ z + c) (z' - z) := by sorry

end CoupledMinMaxHardness.Red
