-- Prove2me | Theorems.hex_05.hex_63.Thm_ProperEqExtensive_Sec21_uvec_update_self
-- name    : ProperEqExtensive.Sec21.uvec_update_self
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:50:48.985594+00:00
-- url     : https://prove2.me/theorems/056325e7-36e9-561c-a96f-1608d8e27d36
-- title:
--   Player $i$'s utility vector $u_i(\cdot,x_{-i})$ does not depend on $x_i$
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form, with utilities
--
--   $$u_i(x)=\sum_{z}\mathrm{pay}_i(z)\prod_{j}x_j[\sigma_j(z)]$$
--
--   summed over the leaves $z$, where $\sigma_j(z)$ is player $j$'s last sequence before $z$. Player $i$'s utility vector $u_i(\cdot,x_{-i})\in\mathbb R^{\Sigma_i}$ has entries
--
--   $$u_i(\cdot,x_{-i})[\sigma]=\sum_{z:\ \sigma_i(z)=\sigma}\mathrm{pay}_i(z)\prod_{j\ne i}x_j[\sigma_j(z)] .$$
--
--   It depends only on the opponents' strategies: for every replacement $y$ of player $i$'s own strategy,
--
--   $$u_i\bigl(\cdot,(y,x_{-i})_{-i}\bigr)=u_i(\cdot,x_{-i}).$$
--
--   This is what makes the best-response problem of player $i$ a linear optimization over $X_i$ with a fixed objective (Section 2.1). It is used whenever a player's strategy is replaced by a best response while the utility vector is held fixed, for example in the definitions of $\varepsilon$-sequentially proper equilibria and in LP (3).
--
--   **Formalization Note** The utility vector is `EFG.uvec i x`, and the replacement is `Function.update x i y`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, pp. 4-5 (PDF pp. 6-7): sequence-form utilities, multilinear in the players' strategies; utility vector u_i(., x_{-i}).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem uvec_update_self (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    Γ.uvec i (Function.update x i y) = Γ.uvec i x := by sorry

end ProperEqExtensive.Sec21
