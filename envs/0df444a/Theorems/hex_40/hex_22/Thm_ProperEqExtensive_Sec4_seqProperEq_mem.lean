-- Prove2me | Theorems.hex_40.hex_22.Thm_ProperEqExtensive_Sec4_seqProperEq_mem
-- name    : ProperEqExtensive.Sec4.seqProperEq_mem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:32:40.765967+00:00
-- url     : https://prove2.me/theorems/4022e77d-960b-5a92-9d83-157d1865e129
-- title:
--   Sequentially proper equilibria are sequence-form strategy profiles
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form, and let $X_i$ be player $i$'s sequence-form polytope:
--
--   $$X_i=\{x_i : x_i[\varnothing]=1,\ x_i[p_j]=\textstyle\sum_{a\in A_j}x_i[ja]\ \text{for every decision point } j,\ x_i\ge0\}.$$
--
--   If $x^\ast$ is a sequentially proper equilibrium of $\Gamma$ (Section 4), then $x^\ast$ is a strategy profile: $x^\ast_i\in X_i$ for every player $i$.
--
--   Here a sequentially proper equilibrium is a limit of $\varepsilon^{(t)}$-sequentially proper equilibria $x^{(t)}$ with $\varepsilon^{(t)}>0$ and $\varepsilon^{(t)}\to0$. Each $x^{(t)}_i$ lies in $X_i$, and $X_i$ is closed, so the limit does too. This is the basic well-definedness property needed before comparing sequentially proper equilibria with normal-form proper equilibria and Nash equilibria.
--
--   **Formalization Note** The hypothesis is `EFG.IsSeqProperEq x`. Convergence is in the product topology on profiles.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, p. 10 (PDF p. 12): sequentially proper equilibria as limit points of eps-sequentially proper equilibria; sequence-form polytope X (Section 2.1).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqProperEq_mem (Γ : EFG) (x : Γ.Profile) (hx : Γ.IsSeqProperEq x) :
    ∀ i, x i ∈ (Γ.T i).seqPoly := by sorry

end ProperEqExtensive.Sec4
