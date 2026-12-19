-- Prove2me | Theorems.hex_1c.hex_7e.Thm_ProperEqExtensive_Sec22_multilinear_affine
-- name    : ProperEqExtensive.Sec22.multilinear_affine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:13:13.903283+00:00
-- url     : https://prove2.me/theorems/1c7ea413-2a16-556c-b274-587f5aaeab5f
-- title:
--   Multilinear circuits are affine in each player's block
-- statement:
--   A multilinear arithmetic circuit is affine in each player's block of inputs.
--
--   Let $C$ be a well-formed arithmetic circuit with $n$ inputs and $p$ outputs, computing $F_C:\mathbb R^n\to\mathbb R^p$. Each input $k$ belongs to a player $\mathrm{blk}(k)$. Suppose $C$ is multilinear in the sense of Section 2.2 of the source:
--   1. $C$ uses only input gates, rational constants, $+$ and $\times$;
--   2. the two operands of every multiplication gate depend, syntactically, on inputs of disjoint sets of players.
--
--   Fix a player $b$ and two inputs $x,y\in\mathbb R^n$ that agree on every coordinate not owned by $b$. Then for every $t\in\mathbb R$,
--
--   $$
--   F_C\big((1-t)\,x+t\,y\big)=(1-t)\,F_C(x)+t\,F_C(y).
--   $$
--
--   In other words, $F_C(x_b,x_{-b})$ is an affine function of player $b$'s block $x_b$ for every fixed $x_{-b}$. This is the property the source's definition of multilinear circuits is designed to guarantee. It is the representation of utilities $u_i$ of polytope games used throughout the paper, where each $u_i(x_j,x_{-j})$ must be affine in $x_j$.
--
--   **Formalization Note** The circuit is `Circuit` (platform definition `ProperEqExtensive_Circuit`), with multilinearity `Circuit.IsMultilinear blk` (operand supports are computed syntactically by `Circuit.supports`) and well-formedness `Circuit.WellFormed`. The line $t\mapsto(1-t)x+ty$ is allowed for all real $t$, not only $t\in[0,1]$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2, p. 6 (PDF p. 8): definition of multilinear arithmetic circuits; Section 2.1, p. 5 (multilinear utilities, u_i(x_j, x_{-j}) affine in x_j).

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

theorem multilinear_affine (C : Circuit) (blk : ℕ → ℕ) (hW : C.WellFormed)
    (hC : C.IsMultilinear blk) (n p b : ℕ) (x y : Fin n → ℝ)
    (hxy : ∀ k : Fin n, blk k ≠ b → x k = y k) (t : ℝ) (o : Fin p) :
    C.toFun p (fun k => (1 - t) * x k + t * y k) o =
      (1 - t) * C.toFun p x o + t * C.toFun p y o := by sorry

end ProperEqExtensive.Sec22
