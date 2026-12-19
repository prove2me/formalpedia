-- Prove2me | Theorems.hex_18.hex_3a.Thm_ProperEqExtensive_Sec2_perfectBR_argmax_best
-- name    : ProperEqExtensive.Sec2.perfectBR_argmax_best
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:48:47.854163+00:00
-- url     : https://prove2.me/theorems/183a7cfe-408e-568e-8663-4c191fe159ac
-- title:
--   The mode of an $\varepsilon$-perfect best response is a best response when $\varepsilon|S_i|<1$
-- statement:
--   Let $G$ be a finite normal-form game, $i$ a player with pure strategies $S_i$, and $\pi$ a profile in which $\pi_i$ is an $\varepsilon$-perfect best response (Definition 2.3): $\pi_i$ is fully mixed, and $\pi_i(a)\le\varepsilon$ whenever some $b$ has $u_i(a,\pi_{-i})<u_i(b,\pi_{-i})$. Suppose
--
--   $$\varepsilon\,|S_i|<1 .$$
--
--   Then every most-played pure strategy is a pure best response: if $\pi_i(a)\ge\pi_i(b)$ for all $b\in S_i$, then
--
--   $$u_i(b,\pi_{-i})\le u_i(a,\pi_{-i})\qquad\text{for all } b\in S_i .$$
--
--   So, once the tremble size is small relative to the number of strategies, the mode of an $\varepsilon$-perfect best response already identifies an exact best response. This is the trembling-hand analogue of the corresponding fact for $\varepsilon$-proper best responses (Definition 2.4), where $\varepsilon<1$ suffices.
--
--   **Formalization Note** $u_i(a,\pi_{-i})$ is `NFGame.devUtil i a π`, and the hypothesis is `NFGame.IsEpsPerfectBR ε i π`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definitions 2.3 and 2.5, p. 5 (PDF p. 7).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectBR_argmax_best {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (i : ι) (hε : ε * Fintype.card (S i) < 1) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsPerfectBR ε i π) (a : S i) (ha : ∀ b, π i b ≤ π i a) :
    ∀ b, G.devUtil i b π ≤ G.devUtil i a π := by sorry

end ProperEqExtensive.Sec2
