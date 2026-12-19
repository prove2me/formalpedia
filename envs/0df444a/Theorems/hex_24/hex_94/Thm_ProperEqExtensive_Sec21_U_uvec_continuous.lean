-- Prove2me | Theorems.hex_24.hex_94.Thm_ProperEqExtensive_Sec21_U_uvec_continuous
-- name    : ProperEqExtensive.Sec21.U_uvec_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:55:21.106453+00:00
-- url     : https://prove2.me/theorems/2494c39e-844b-5525-bfdf-c930977a52f9
-- title:
--   Utilities $u_i(x)$ and utility vectors $u_i(\cdot,x_{-i})$ are continuous in the profile
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form, with utilities
--
--   $$u_i(x)=\sum_z\mathrm{pay}_i(z)\prod_jx_j[\sigma_j(z)]$$
--
--   and utility vectors $u_i(\cdot,x_{-i})\in\mathbb R^{\Sigma_i}$, whose $\sigma$-entry sums $\mathrm{pay}_i(z)\prod_{j\ne i}x_j[\sigma_j(z)]$ over the leaves $z$ with $\sigma_i(z)=\sigma$. Both
--
--   $$x\mapsto u_i(x)\qquad\text{and}\qquad x\mapsto u_i(\cdot,x_{-i})$$
--
--   are continuous functions of the profile $x$.
--
--   Continuity in the profile is the basic regularity behind all limit arguments of the paper. These include passing from $\varepsilon$-sequentially proper equilibria to sequentially proper equilibria (Section 4), the compactness and fixed-point arguments for existence, and the FIXP formulation of Section 5. Both maps are polynomials (multilinear in the players' strategies), hence continuous.
--
--   **Formalization Note** The maps are `EFG.U i` and `EFG.uvec i`, on `EFG.Profile` with the product topology.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, pp. 4-5 (PDF pp. 6-7): multilinear sequence-form utilities.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem U_uvec_continuous (Γ : EFG) (i : Fin Γ.n) :
    Continuous (fun x : Γ.Profile => Γ.U i x) ∧ Continuous (fun x : Γ.Profile => Γ.uvec i x) := by sorry

end ProperEqExtensive.Sec21
