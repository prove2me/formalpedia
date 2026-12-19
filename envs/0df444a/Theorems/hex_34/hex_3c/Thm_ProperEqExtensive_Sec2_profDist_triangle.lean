-- Prove2me | Theorems.hex_34.hex_3c.Thm_ProperEqExtensive_Sec2_profDist_triangle
-- name    : ProperEqExtensive.Sec2.profDist_triangle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:12:54.405341+00:00
-- url     : https://prove2.me/theorems/343ccf92-aee2-568a-95d0-03856d0e4a66
-- title:
--   The profile distance $\|x-y\|_2$ satisfies the triangle inequality
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form, and for profiles $x,y$ let
--
--   $$\operatorname{dist}(x,y)=\Bigl(\sum_i\sum_{\sigma\in\Sigma_i}(x_i[\sigma]-y_i[\sigma])^2\Bigr)^{1/2}$$
--
--   be the Euclidean distance over all coordinates of all players. This is the distance in which approximate solutions are measured in Section 2.2.2: a $\delta$-near proper equilibrium is a profile within distance $\delta$ of an exact one. Then $\operatorname{dist}$ is a pseudometric:
--
--   1. $\operatorname{dist}(x,x)=0$;
--   2. $\operatorname{dist}(x,y)=\operatorname{dist}(y,x)$;
--   3. $\operatorname{dist}(x,z)\le\operatorname{dist}(x,y)+\operatorname{dist}(y,z)$.
--
--   The triangle inequality is what lets approximation errors be combined. For example, a profile $\delta/2$-close to an $\varepsilon$-sequentially proper equilibrium that is itself $\delta/2$-close to an exact equilibrium is $\delta$-close to that equilibrium.
--
--   **Formalization Note** The distance is `EFG.profDist`. The proof identifies it with the Euclidean norm on $\mathbb R^{\bigsqcup_i\Sigma_i}$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2.2, p. 6 (PDF p. 8): delta-near equilibria measured in Euclidean distance.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem profDist_triangle (Γ : EFG) (x y z : Γ.Profile) :
    Γ.profDist x x = 0 ∧ Γ.profDist x y = Γ.profDist y x ∧
      Γ.profDist x z ≤ Γ.profDist x y + Γ.profDist y z := by sorry

end ProperEqExtensive.Sec2
