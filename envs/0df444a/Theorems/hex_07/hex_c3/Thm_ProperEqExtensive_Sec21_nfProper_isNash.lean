-- Prove2me | Theorems.hex_07.hex_c3.Thm_ProperEqExtensive_Sec21_nfProper_isNash
-- name    : ProperEqExtensive.Sec21.nfProper_isNash
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:30:19.524667+00:00
-- url     : https://prove2.me/theorems/07c3d591-d368-50d4-9e43-f3b37c1d9ba9
-- title:
--   Normal-form proper equilibria of extensive-form games are Nash equilibria
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form with pure sequence-form strategy sets $S_i$ and multilinear utilities $U_i$. If $x=(x_1,\dots,x_n)$ is a normal-form proper equilibrium of $\Gamma$, then $x$ is a Nash equilibrium in sequence form: no player can gain by deviating to a pure sequence-form strategy,
--
--   $$U_i(s_i,x_{-i})\le U_i(x)\qquad\text{for all players } i \text{ and all } s_i\in S_i.$$
--
--   Proper equilibrium is a refinement of Nash equilibrium (Section 2 of the paper). This statement records the refinement at the level of sequence-form points, which is how the paper represents equilibria of extensive-form games (Section 2.1).
--
--   **Formalization Note** Normal-form proper equilibria of $\Gamma$ are `EFG.IsNFProperEqPoint`. The utility $U_i$ is `EFG.U`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2, pp. 4–5 (PDF pp. 6–7): Definitions 2.2–2.5 (proper equilibria refine Nash equilibria) and §2.1 (equilibria of polytope games as points).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive NFGame Classical

theorem nfProper_isNash (Γ : EFG) (x : Γ.Profile) (h : Γ.IsNFProperEqPoint x) :
    ∀ (i : Fin Γ.n) (s : ↥((Γ.T i).pure)),
      Γ.U i (Function.update x i (s : Fin (Γ.T i).m → ℝ)) ≤ Γ.U i x := by sorry

end ProperEqExtensive.Sec21
