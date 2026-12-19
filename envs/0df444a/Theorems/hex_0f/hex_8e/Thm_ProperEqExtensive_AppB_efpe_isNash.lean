-- Prove2me | Theorems.hex_0f.hex_8e.Thm_ProperEqExtensive_AppB_efpe_isNash
-- name    : ProperEqExtensive.AppB.efpe_isNash
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:14:20.624375+00:00
-- url     : https://prove2.me/theorems/0f8e8612-6bec-59d2-bd2f-990d0eb09944
-- title:
--   Extensive-form perfect equilibria are Nash equilibria (Figure 3)
-- statement:
--   Extensive-form perfect equilibria are Nash equilibria. This is one of the refinement relations in Figure 3 of Appendix B, where it is the composite of the arrows Nash → subgame-perfect → sequential → extensive-form perfect.
--
--   Let $\Gamma$ be an $n$-player extensive-form game with perfect recall, given in sequence form: player $i$ has sequence-form polytope $\mathcal X_i$, and $u_i(x_{-i})$ is its utility vector against the other players' strategies. Suppose $x=(x_1,\dots,x_n)$ is an **extensive-form perfect equilibrium** (Selten 1975). That is, $x$ is the limit of profiles $x(t)$ with $\varepsilon(t)\downarrow 0$ in which every player is fully mixed and, at each of its decision points $j$, puts behavioral probability at most $\varepsilon(t)$ on every action whose local value is not maximal:
--
--   $$
--   W_{x_i(t)}(ja) < W_{x_i(t)}(ja') \;\Longrightarrow\; x_i(t)[ja] \le \varepsilon(t)\, x_i(t)[p_j].
--   $$
--
--   Here the local value $W$ is the conditional expected utility of the subtree, computed with the player's own trembling continuation. Then for every player $i$,
--
--   $$
--   x_i \in \mathcal X_i \qquad\text{and}\qquad \langle u_i(x_{-i}),\, y\rangle \;\le\; \langle u_i(x_{-i}),\, x_i\rangle \quad\text{for all } y\in\mathcal X_i ,
--   $$
--
--   so $x$ is a Nash equilibrium.
--
--   The quasi-perfect case of Figure 3 is treated separately on the platform. There, optimal continuation values are compared. Here only local values under the player's own trembles are compared, so local optimality has to be propagated up the tree before taking the limit.
--
--   **Formalization Note** Extensive-form perfection is the definition `EFG.IsExtPerfectEq` in `Def_ProperEqExtensive_EFPE`, with local value `TFDP.subVal`. The conclusion has the same form as `ProperEqExtensive.Sec2.qpe_isNash`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix B, Figure 3 (p. 20, PDF p. 22): 'Extensive-form perfect equilibria' refine 'Sequential equilibria', which refine 'Subgame-perfect equilibria', which refine 'Nash equilibria'. Definition: Selten 1975, Int. J. Game Theory 4:25-55.

import Mathlib
import Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE

namespace ProperEqExtensive.AppB

open ProperEqExtensive

theorem efpe_isNash (Γ : EFG) (x : Γ.Profile) (h : Γ.IsExtPerfectEq x) :
    ∀ i, x i ∈ (Γ.T i).seqPoly ∧
      ∀ y ∈ (Γ.T i).seqPoly, ip (Γ.uvec i x) y ≤ ip (Γ.uvec i x) (x i) := by sorry

end ProperEqExtensive.AppB
