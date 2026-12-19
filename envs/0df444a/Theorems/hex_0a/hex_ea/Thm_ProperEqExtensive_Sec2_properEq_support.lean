-- Prove2me | Theorems.hex_0a.hex_ea.Thm_ProperEqExtensive_Sec2_properEq_support
-- name    : ProperEqExtensive.Sec2.properEq_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:26:07.890457+00:00
-- url     : https://prove2.me/theorems/0aeaecfd-95fa-5731-8d6a-9d32d60c386e
-- title:
--   Proper equilibria put no mass on strictly dominated-in-payoff pure strategies
-- statement:
--   Let $G$ be a finite normal-form game and let $\pi^\ast$ be a proper equilibrium (Definition 2.5): a limit of $\varepsilon^{(t)}$-proper equilibria $\pi^{(t)}$ with $\varepsilon^{(t)}>0$ and $\varepsilon^{(t)}\to0$. Then no player puts probability on a pure strategy that is strictly worse than another one against $\pi^\ast$:
--
--   $$u_i(a,\pi^\ast_{-i})<u_i(b,\pi^\ast_{-i})\ \Longrightarrow\ \pi^\ast_i(a)=0 .$$
--
--   This is the best-response property of proper equilibria. It shows directly that every proper equilibrium is a Nash equilibrium (every strategy in the support of $\pi^\ast_i$ is a best pure response), and it is the normal-form analogue of the support statement for sequentially proper equilibria in Section 4.
--
--   **Formalization Note** $u_i(a,\pi_{-i})$ is `NFGame.devUtil i a π`, and the hypothesis is `NFGame.IsProperEq`. The proof uses continuity of `devUtil` in the profile.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definitions 2.4-2.5, p. 5 (PDF p. 7).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properEq_support {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πs : ∀ j, S j → ℝ) (h : G.IsProperEq πs) (i : ι) (a b : S i)
    (hlt : G.devUtil i a πs < G.devUtil i b πs) : πs i a = 0 := by sorry

end ProperEqExtensive.Sec2
